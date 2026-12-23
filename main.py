# -*- coding: utf-8 -*-
import os
import re
import csv
import json
import time
import sqlite3
import asyncio
import threading
from datetime import datetime, timedelta, timezone
from collections import defaultdict, deque

from kivy.app import App
from kivy.clock import Clock
from kivy.uix.boxlayout import BoxLayout
from kivy.uix.gridlayout import GridLayout
from kivy.uix.scrollview import ScrollView
from kivy.uix.label import Label
from kivy.uix.button import Button
from kivy.uix.textinput import TextInput
from kivy.uix.spinner import Spinner
from kivy.uix.popup import Popup
from kivy.uix.tabbedpanel import TabbedPanel, TabbedPanelItem
from kivy.uix.checkbox import CheckBox
from kivy.core.window import Window

from telethon import TelegramClient, events, utils
from telethon.errors import SessionPasswordNeededError, FloodWaitError
from telethon.tl.functions.messages import CheckChatInviteRequest

# ══════════════════════════════════════════════════════════════
# الثوابت
# ══════════════════════════════════════════════════════════════
DEFAULT_API_ID = 2040
DEFAULT_API_HASH = 'b18441a1ff607e10a989891a5462e627'
REPORT_TARGET = '@Abosalehggggg'
DAMASCUS_OFFSET_HOURS = 3

DEFAULT_EXCLUSION_TEXT = 'تم استبدال'
HEARTBEAT_INTERVAL = 90 * 60
PREPARE_RETRY_DELAY = 5 * 60
PREPARE_MAX_ATTEMPTS = 3

SEND_INTERVAL_SEC = 0.1
RESPONSE_TIMEOUT_SEC = 4.0
RESPONSE_POLL_SEC = 0.2
RESPONSE_FETCH_LIMIT = 15
RESPONSE_IDLE_TICKS = 3
SINGLE_USE_COOLDOWN_SEC = 24 * 3600

DIR_MARKS_RE = re.compile(r'[\u200e\u200f\u202a-\u202e\u2066-\u2069\ufeff]')

DEFAULT_CODE_PATTERN = (
    r'(?<![A-Za-z0-9_-])'
    r'(?=[A-Za-z0-9_-]*[A-Za-z])'
    r'(?=[A-Za-z0-9_-]*\d)'
    r'[A-Za-z0-9_-]{6,40}'
    r'(?![A-Za-z0-9_-])'
)

_IGNORE_WORDS = {
    'start', 'click', 'here', 'join', 'gift', 'code', 'promo',
    'free', 'redeem', 'coupon', 'bonus', 'check', 'https', 'http',
    'www', 'com', 'telegram', 'channel', 'group', 'update', 'available',
    'special', 'premium', 'members', 'website', 'details', 'community',
    'subscribe', 'follow', 'share', 'winner', 'claim', 'reward',
    'wionsyp', 'kingshot', 'maya', 'albrens', 'ichancy',
}

DEFAULT_KEYWORDS = [
    'برومو كود', 'بروموكود', 'برومو',
    'تم انشاء', 'تم إنشاء', 'انشاء كود', 'إنشاء كود',
    'الأكواد', 'الاكواد', 'الأكوااد', 'الاكوااد',
    'أكواد', 'اكواد', 'أكوااد', 'اكوااد',
    'أكواد الهدايا', 'اكواد الهدايا',
    'كود هدية', 'كود الهدية', 'كود هدايا',
    'كود صالح', 'أكواد صالحة', 'اكواد صالحة',
    'promo code', 'gift code', 'coupon code',
]

GIFT_EMOJIS = ('🎁', '🧧', '🎀', '💝', '🎊', '🟩')
GIFT_STRONG_KEYWORDS = (
    'كود هدية', 'كود الهدية', 'تفعيل كود', 'استبدال كود',
    'كود هدايا', 'redeem code', 'gift code'
)
GIFT_KEYWORDS = (
    'هدية', 'هدايا', 'كود', 'أكواد', 'اكواد', 'كوبون', 'كوبونات',
    'قسيمة', 'قسائم', 'جائزة', 'جوائز', 'استبدال', 'تفعيل',
    'redeem', 'gift', 'code', 'coupon', 'promo', 'voucher', 'bonus'
)

# ══════════════════════════════════════════════════════════════
# دوال مساعدة (نفس النسخة الأصلية)
# ══════════════════════════════════════════════════════════════
def get_damascus_midnight_utc():
    now_utc = datetime.now(timezone.utc)
    damascus_now = now_utc + timedelta(hours=DAMASCUS_OFFSET_HOURS)
    damascus_midnight = damascus_now.replace(hour=0, minute=0, second=0, microsecond=0)
    return (damascus_midnight - timedelta(hours=DAMASCUS_OFFSET_HOURS)).strftime("%Y-%m-%d %H:%M:%S")

def utc_to_damascus_display(utc_str):
    try:
        utc_dt = datetime.strptime(utc_str, "%Y-%m-%d %H:%M:%S").replace(tzinfo=timezone.utc)
        return (utc_dt + timedelta(hours=DAMASCUS_OFFSET_HOURS)).strftime("%Y-%m-%d %H:%M:%S")
    except Exception:
        return utc_str

def clean_text(text):
    text = re.sub(r'[\u064B-\u065F\u0670\u0640\u200c\u200d\ufe0f]', '', text or "")
    return re.sub(r'[^\w\s]', '', text, flags=re.UNICODE).strip().lower()

def normalize_for_match(text):
    t = clean_text(text)
    t = re.sub(r'[أإآ]', 'ا', t)
    t = t.replace('ى', 'ي')
    t = re.sub(r'\s+', ' ', t).strip()
    return t

def get_link_keywords(raw_keyword):
    kw = (raw_keyword or '').strip()
    if kw == '*':
        return None
    if not kw:
        return list(DEFAULT_KEYWORDS)
    parts = [p.strip() for p in re.split(r'[,،|\n;]+', kw) if p.strip()]
    return parts if parts else list(DEFAULT_KEYWORDS)

def message_matches_keywords(text, raw_keyword):
    kws = get_link_keywords(raw_keyword)
    if kws is None:
        return True
    norm_text = normalize_for_match(text)
    return any(normalize_for_match(k) in norm_text for k in kws if k)

def find_button(message, target_text=None, keywords=None):
    if not message or not message.reply_markup:
        return None
    if target_text and target_text.strip():
        target_clean = clean_text(target_text)
        for row in message.reply_markup.rows:
            for btn in row.buttons:
                btn_clean = clean_text(btn.text)
                if target_clean and (target_clean in btn_clean or btn_clean in target_clean):
                    return btn.text
    if keywords:
        for row in message.reply_markup.rows:
            for btn in row.buttons:
                btn_clean = clean_text(btn.text)
                if any(kw in btn_clean for kw in keywords):
                    return btn.text
    return None

def find_gift_button(message, target_text=None):
    if not message or not message.reply_markup:
        return None
    if target_text and target_text.strip():
        found = find_button(message, target_text, None)
        if found:
            return found
    emoji_match = None
    strong_match = None
    weak_match = None
    for row in message.reply_markup.rows:
        for btn in row.buttons:
            raw = btn.text or ""
            cleaned = clean_text(raw)
            if any(e in raw for e in GIFT_EMOJIS):
                if any(k in cleaned for k in GIFT_STRONG_KEYWORDS):
                    return btn.text
                if emoji_match is None:
                    emoji_match = btn.text
                continue
            if any(k in cleaned for k in GIFT_STRONG_KEYWORDS):
                if strong_match is None:
                    strong_match = btn.text
                continue
            if any(k in cleaned for k in GIFT_KEYWORDS):
                if weak_match is None:
                    weak_match = btn.text
    return emoji_match or strong_match or weak_match

def find_top_button(message, target_text=None):
    kw = ['ألعاب', 'العاب', 'جوائز', 'games', 'prizes', 'قائمة', 'menu']
    return find_button(message, target_text, kw)

def clean_channel_name(name):
    s = str(name or '').strip()
    if not s:
        return ''
    m_inv = re.search(r'(?:t\.me|telegram\.me|telegram\.dog)/(?:\+|joinchat/)([A-Za-z0-9_-]+)', s, flags=re.I)
    if m_inv:
        return f"https://t.me/+{m_inv.group(1)}"
    if s.startswith('+') and re.fullmatch(r'\+[A-Za-z0-9_-]+', s):
        return f"https://t.me/{s}"
    s2 = re.sub(r'^(https?://)?(www\.)?(t\.me|telegram\.me|telegram\.dog)/', '', s, flags=re.I)
    s2 = s2.strip('/').split('?')[0].strip()
    if re.fullmatch(r'-?\d+', s2):
        try:
            return str(int(s2))
        except Exception:
            return s2
    if not s2.startswith('@'):
        s2 = '@' + s2
    return s2

def clean_bot_name(name):
    name = str(name or '').strip()
    if not name:
        return ''
    if "t.me/" in name:
        name = name.split("t.me/")[-1].strip("/")
    if not name.startswith("@") and not name.startswith("-"):
        name = "@" + name
    return name

def strip_urls(text):
    text = re.sub(r'https?://\S+', ' ', text or "")
    text = re.sub(r'\bt\.me/\S+', ' ', text)
    text = re.sub(r'@\w+', ' ', text)
    return text

def extract_codes(text, custom_regex=None):
    if not text:
        return []
    text = DIR_MARKS_RE.sub('', text)
    cleaned = strip_urls(text)
    if custom_regex and custom_regex.strip():
        pat = custom_regex.strip()
        try:
            found = [m.group(0) for m in re.finditer(pat, cleaned)]
            if found:
                return list(dict.fromkeys(found))
        except re.error:
            pass
        try:
            wrapped = rf'(?<![A-Za-z0-9_])({pat})(?![A-Za-z0-9_])'
            found = [m.group(0) for m in re.finditer(wrapped, cleaned)]
            if found:
                return list(dict.fromkeys(found))
        except re.error:
            pass
    matches = re.findall(DEFAULT_CODE_PATTERN, cleaned)
    return list(dict.fromkeys([w for w in matches if w.lower() not in _IGNORE_WORDS]))

def is_failure_response(txt):
    t = (txt or "").lower().strip()
    if not t:
        return False
    patterns = [
        r'غير\s*صحيح', r'غير\s*صالحة?', r'غير\s*صحيحة',
        r'خطأ', r'خطا', r'خاطئ', r'خاطئة',
        r'فشل', r'منتهي', r'منتهية', r'مستخدم', r'مستعمل',
        r'تم\s*استخدامه', r'استخدم\s*بالفعل', r'طول\s*بالك', r'محظور',
        r'invalid', r'expired', r'already\s+used', r'error', r'failed',
        r'لا\s*يمكن', r'غير\s*متاح', r'انتهى', r'انتهت', r'مباع',
        r'تم\s*الاستخدام', r'already\s+redeemed', r'not\s+available',
        r'cannot\s+be\s+used', r'no\s+longer\s+valid', r'not\s+valid',
        r'كود\s*غير', r'لم\s*يتم', r'ليس\s*صحيح', r'غير\s*فعال',
        r'❌', r'🚫', r'⛔',
    ]
    return any(re.search(p, t) for p in patterns)

def is_success_response(txt):
    t = (txt or "").lower().strip()
    if not t:
        return False
    if is_failure_response(t):
        return False
    patterns = [
        r'تم\s*استبدال', r'تم\s*تفعيل', r'بنجاح', r'ناجح',
        r'تمت\s*إضافة', r'تم\s*إضافة', r'تم\s*شحن',
        r'coupon\s+redeemed', r'code\s+redeemed',
        r'redeemed\s+successfully', r'successfully\s+activated',
        r'successfully\s+redeemed', r'مبروك', r'congrat',
        r'الكود\s*فعال', r'تم\s*قبول\s*الكود', r'قبل\s*الكود',
        r'الكود\s*صحيح', r'كود\s*صحيح',
        r'تم\s*التسجيل', r'تم\s*الحصول', r'حصلت\s*على',
        r'your\s+code\s+is\s+valid', r'\bvalid\s+code\b',
        r'code\s+accepted', r'bonus\s+added',
        r'reward\s+credited', r'code\s+is\s+valid',
        r'✅',
    ]
    return any(re.search(p, t) for p in patterns)

def is_pending_response(txt):
    t = (txt or "").lower()
    return any(re.search(p, t) for p in [r'انتظر', r'جاري', r'معالجة', r'قيد', r'wait', r'processing', r'loading'])

def needs_reclick(txt):
    t = (txt or "").lower()
    return any(k in t for k in ["اضغط", "click", "زر", "button", "start", "أرسل الكود", "ارسل الكود"])

async def get_last_message_id(client, chat):
    try:
        msgs = await client.get_messages(chat, limit=1)
        return msgs[0].id if msgs else 0
    except Exception:
        return 0

async def wait_new_messages(client, bot, after_id, timeout=6.0, poll=0.2):
    start = time.time()
    while time.time() - start < timeout:
        try:
            msgs = await client.get_messages(bot, limit=RESPONSE_FETCH_LIMIT)
            candidates = [m for m in msgs if (not m.out) and m.id > after_id]
            if candidates:
                return candidates
        except Exception:
            pass
        await asyncio.sleep(poll)
    return []

async def resolve_channel_entity(client, channel_input):
    s = str(channel_input or '').strip()
    if not s:
        raise ValueError("معرف القناة فارغ")
    m_inv = re.search(r'(?:t\.me|telegram\.me|telegram\.dog)/(?:\+|joinchat/)([A-Za-z0-9_-]+)', s, flags=re.I)
    if not m_inv and s.startswith('+'):
        m_inv = re.match(r'\+([A-Za-z0-9_-]+)', s)
    if m_inv:
        invite_hash = m_inv.group(1)
        try:
            res = await client(CheckChatInviteRequest(invite_hash))
            chat = getattr(res, 'chat', None)
            if chat:
                return chat
        except Exception:
            pass
        try:
            return await client.get_entity(f'https://t.me/+{invite_hash}')
        except Exception as e:
            raise ValueError(f"تعذر حل رابط الدعوة: {e}")
    if re.fullmatch(r'-?\d+', s):
        num = int(s)
        try:
            return await client.get_entity(num)
        except Exception:
            pass
        try:
            async for dialog in client.iter_dialogs():
                ent = dialog.entity
                if ent is None:
                    continue
                eid = getattr(ent, 'id', None)
                if eid == num:
                    return ent
                try:
                    if utils.get_peer_id(ent) == num:
                        return ent
                except Exception:
                    pass
                if num < 0 and str(num).startswith('-100'):
                    try:
                        if eid == int(str(num)[4:]):
                            return ent
                    except Exception:
                        pass
        except Exception:
            pass
        raise ValueError(f"Cannot find any entity corresponding to {num}")
    uname = re.sub(r'^(https?://)?(www\.)?(t\.me|telegram\.me|telegram\.dog)/', '', s, flags=re.I)
    uname = uname.strip('/').split('?')[0].strip()
    if not uname.startswith('@'):
        uname = '@' + uname
    try:
        return await client.get_entity(uname)
    except Exception as e:
        raise ValueError(f"تعذر الوصول للقناة {uname}: {e}")


# ══════════════════════════════════════════════════════════════
# LoginThread (Threading Python بدلاً من QThread)
# ══════════════════════════════════════════════════════════════
class LoginThread(threading.Thread):
    def __init__(self, phone, session_name, on_otp, on_pass, on_success, on_fail):
        super().__init__(daemon=True)
        self.phone = phone
        self.session_name = session_name
        self.on_otp = on_otp
        self.on_pass = on_pass
        self.on_success = on_success
        self.on_fail = on_fail
        self.otp_code = None
        self.password = None
        self.is_cancelled = False
        self._otp_received = False
        self._pass_received = False

    def submit_otp(self, code):
        self.otp_code = (code or '').strip()
        self._otp_received = True

    def submit_password(self, pwd):
        self.password = pwd
        self._pass_received = True

    def cancel(self):
        self.is_cancelled = True

    def run(self):
        async def process():
            client = None
            try:
                client = TelegramClient(
                    self.session_name, DEFAULT_API_ID, DEFAULT_API_HASH,
                    connection_retries=3, retry_delay=3, timeout=30, use_ipv6=False,
                    flood_sleep_threshold=60
                )
                await client.connect()
                if not client.is_connected():
                    self.on_fail("تعذر الاتصال بسيرفرات تيليجرام")
                    return
                if await client.is_user_authorized():
                    self.on_success()
                    return
                try:
                    await client.send_code_request(self.phone)
                except FloodWaitError as e:
                    self.on_fail(f"حظر مؤقت: {e.seconds} ثانية")
                    return
                except Exception as e:
                    self.on_fail(f"فشل إرسال الرمز: {type(e).__name__}: {e}")
                    return
                self.on_otp("تم إرسال الرمز")
                waited = 0.0
                while not self._otp_received and not self.is_cancelled:
                    await asyncio.sleep(0.3)
                    waited += 0.3
                    if waited > 300:
                        self.on_fail("انتهت مهلة إدخال الرمز")
                        return
                if self.is_cancelled:
                    return
                try:
                    await client.sign_in(self.phone, self.otp_code)
                except SessionPasswordNeededError:
                    self.on_pass()
                    waited = 0.0
                    while not self._pass_received and not self.is_cancelled:
                        await asyncio.sleep(0.3)
                        waited += 0.3
                        if waited > 300:
                            self.on_fail("انتهت مهلة كلمة المرور")
                            return
                    if self.is_cancelled:
                        return
                    try:
                        await client.sign_in(password=self.password)
                    except Exception as e:
                        self.on_fail(f"كلمة المرور خاطئة: {e}")
                        return
                except Exception as e:
                    self.on_fail(f"رمز خاطئ: {type(e).__name__}: {e}")
                    return
                if await client.is_user_authorized():
                    self.on_success()
                else:
                    self.on_fail("فشل تسجيل الدخول")
            except Exception as e:
                self.on_fail(f"خطأ: {type(e).__name__}: {e}")
            finally:
                if client:
                    try:
                        await client.disconnect()
                    except Exception:
                        pass
        asyncio.run(process())


# ══════════════════════════════════════════════════════════════
# MonitorThread — كل منطق المراقبة والإرسال (منسوخ من نسخة الكمبيوتر)
# ══════════════════════════════════════════════════════════════
class MonitorThread(threading.Thread):
    def __init__(self, db_path, ui_callback):
        super().__init__(daemon=True)
        self.db_path = db_path
        self.ui = ui_callback  # callback(kind, data)
        self.is_running = True
        self.loop = None
        self.clients = {}
        self.seen_messages = set()
        self.links_by_id = {}
        self.links_by_channel = defaultdict(list)
        self.accounts_info = {}
        self.account_speed = {}
        self.account_status = {}
        self.account_sent = defaultdict(int)
        self.account_success = defaultdict(int)
        self.account_fail = defaultdict(int)
        self.groups = defaultdict(list)
        self.group_pools = {}
        self.group_events = {}
        self.group_worker_active = set()
        self.single_redeemed = set()
        self.single_in_flight = set()
        self.single_use_cooldown = {}
        self.busy_accounts = set()
        self.daily_counts = {}
        self.channel_monitors = {}
        self.bot_prepared = {}
        self.prepare_attempts = {}
        self.prepare_in_progress = set()
        self.last_prepare_time = 0
        self._tasks = set()
        self.workers_started = False
        self._last_date = None
        self._group_warn_last = {}
        self._bot_entities = {}

    def spawn(self, coro):
        t = asyncio.create_task(coro)
        self._tasks.add(t)
        t.add_done_callback(self._tasks.discard)
        return t

    def stop(self):
        self.is_running = False
        if self.loop and self.loop.is_running():
            try:
                self.loop.call_soon_threadsafe(self.loop.stop)
            except Exception:
                pass

    def _emit(self, kind, data):
        try:
            self.ui(kind, data)
        except Exception:
            pass

    def _status(self, msg):
        self._emit('status', msg)

    def _stage(self, n, complete, msg):
        self._emit('stage', (n, complete, msg))

    def _new_log(self, acc, ch, bot, code, tm, res, rep):
        self._emit('log', (acc, ch, bot, code, tm, res, rep))

    def _acc_status(self):
        payload = []
        for acc_id, info in self.accounts_info.items():
            payload.append({
                'id': acc_id, 'name': info['name'],
                'status': self.account_status.get(acc_id, "غير متصل"),
                'sent': self.account_sent.get(acc_id, 0),
                'success': self.account_success.get(acc_id, 0),
                'fail': self.account_fail.get(acc_id, 0),
            })
        self._emit('accounts', payload)

    def _stats(self):
        self._emit('stats', {
            'connected': len(self.clients),
            'total': len(self.accounts_info),
            'single_redeemed': len(self.single_redeemed),
            'pool_size': sum(len(q) for q in self.group_pools.values()),
        })

    def _current_damascus_date(self):
        return (datetime.now(timezone.utc) + timedelta(hours=DAMASCUS_OFFSET_HOURS)).date()

    def _in_cooldown(self, acc_id, bot):
        exp = self.single_use_cooldown.get((acc_id, bot))
        if not exp:
            return False
        if time.time() >= exp:
            self.single_use_cooldown.pop((acc_id, bot), None)
            return False
        return True

    def _set_cooldown(self, acc_id, bot):
        self.single_use_cooldown[(acc_id, bot)] = time.time() + SINGLE_USE_COOLDOWN_SEC

    def run(self):
        while self.is_running:
            try:
                self.loop = asyncio.new_event_loop()
                asyncio.set_event_loop(self.loop)
                self.loop.run_until_complete(self._main_loop())
                if self.is_running:
                    time.sleep(3)
            except Exception as e:
                self._status(f"انقطع الاتصال: {e} — إعادة المحاولة...")
                time.sleep(10)
            finally:
                if self.loop:
                    try:
                        self.loop.close()
                    except Exception:
                        pass

    async def _main_loop(self):
        # ═══ تحميل البيانات ═══
        self.clients.clear()
        self.channel_monitors.clear()
        self.bot_prepared.clear()
        self.prepare_attempts.clear()
        self.prepare_in_progress.clear()
        self.busy_accounts.clear()
        self.single_redeemed.clear()
        self.single_in_flight.clear()
        self.single_use_cooldown.clear()
        self.groups.clear()
        self.group_pools.clear()
        self.group_events.clear()
        self.group_worker_active.clear()
        self._bot_entities.clear()
        self.workers_started = False
        self._last_date = self._current_damascus_date()

        conn = sqlite3.connect(self.db_path, timeout=30, check_same_thread=False)
        conn.execute("PRAGMA journal_mode=WAL;")
        cur = conn.cursor()
        cur.execute("SELECT id, name, phone, status FROM accounts")
        for acc_id, name, phone, status in cur.fetchall():
            self.accounts_info[acc_id] = {'name': name, 'phone': phone, 'status': status}
            self.account_status[acc_id] = "غير متصل"
        cur.execute("""SELECT id, account_id, channel, bot, keyword, daily_limit,
                              single_use, button_name, button_name2, regex_pattern,
                              batch_size, reclick_gift, exclusion_text, enabled FROM links""")
        for row in cur.fetchall():
            lid = row[0]
            bs = row[10] if row[10] is not None and row[10] >= 1 else 1
            link = {
                'id': lid, 'account_id': row[1],
                'channel': clean_channel_name(row[2]),
                'bot': clean_bot_name(row[3]),
                'keyword': row[4] or '', 'daily_limit': row[5] or 0,
                'single_use': row[6] or 0, 'button_name': row[7] or '',
                'button_name2': row[8] or '', 'regex_pattern': row[9] or '',
                'batch_size': bs,
                'reclick_gift': row[11] if row[11] is not None else 0,
                'exclusion_text': row[12] or DEFAULT_EXCLUSION_TEXT,
                'enabled': 1 if (row[13] is None or row[13]) else 0,
            }
            self.links_by_id[lid] = link
            self.links_by_channel[link['channel']].append(link)
            gkey = (link['channel'], link['bot'], link['single_use'])
            self.groups[gkey].append(link)
            if gkey not in self.group_pools:
                self.group_pools[gkey] = deque()
                self.group_events[gkey] = asyncio.Event()

        midnight = get_damascus_midnight_utc()
        cur.execute("""SELECT account_id, bot, COUNT(*) FROM gift_logs
                       WHERE result='success' AND timestamp>=? GROUP BY account_id, bot""", (midnight,))
        for acc_id, bot, cnt in cur.fetchall():
            self.daily_counts[(acc_id, clean_bot_name(bot))] = cnt
        cur.execute("""SELECT DISTINCT g.code FROM gift_logs g
                       JOIN links l ON g.account_id=l.account_id AND g.bot=l.bot
                       WHERE l.single_use=1 AND g.result='success'""")
        for (code,) in cur.fetchall():
            self.single_redeemed.add(code)
        cutoff_utc = (datetime.now(timezone.utc) - timedelta(seconds=SINGLE_USE_COOLDOWN_SEC)).strftime("%Y-%m-%d %H:%M:%S")
        cur.execute("""SELECT g.account_id, g.bot, MAX(g.timestamp) FROM gift_logs g
                       JOIN links l ON g.account_id=l.account_id AND g.bot=l.bot
                       WHERE l.single_use=1 AND g.result='success' AND g.timestamp>=?
                       GROUP BY g.account_id, g.bot""", (cutoff_utc,))
        for acc_id, bot, ts in cur.fetchall():
            try:
                dt = datetime.strptime(ts, "%Y-%m-%d %H:%M:%S").replace(tzinfo=timezone.utc)
                exp_epoch = dt.timestamp() + SINGLE_USE_COOLDOWN_SEC
                if exp_epoch > time.time():
                    self.single_use_cooldown[(acc_id, clean_bot_name(bot))] = exp_epoch
            except Exception:
                pass
        conn.close()

        enabled_links = [l for l in self.links_by_id.values() if l.get('enabled', 1)]
        if not enabled_links:
            self._stage(1, False, "لا توجد روابط مفعّلة")
            return

        # ═══ المرحلة 1: الاتصال ═══
        linked_acc_ids = set(l['account_id'] for l in enabled_links)
        self._stage(1, False, f"جاري الاتصال بـ {len(linked_acc_ids)} حساب...")
        for acc_id in linked_acc_ids:
            info = self.accounts_info.get(acc_id)
            if not info or info['status'] != 'متصل ✅':
                self.account_status[acc_id] = "غير متصل"
                continue
            try:
                client = TelegramClient(
                    f"session_{acc_id}", DEFAULT_API_ID, DEFAULT_API_HASH,
                    connection_retries=2, retry_delay=5, timeout=20, use_ipv6=False
                )
                t0 = time.time()
                await client.connect()
                if not await client.is_user_authorized():
                    await client.disconnect()
                    self.account_status[acc_id] = "جلسة غير صالحة"
                    continue
                try:
                    await client.get_me()
                    self.account_speed[acc_id] = time.time() - t0
                except Exception:
                    self.account_speed[acc_id] = 999
                self.clients[acc_id] = client
                self.account_status[acc_id] = "متصل"
            except Exception as e:
                self.account_status[acc_id] = f"فشل ({e})"
            await asyncio.sleep(0.4)

        self._stage(1, True, f"متصل {len(self.clients)}/{len(linked_acc_ids)}")
        self._acc_status()
        self._stats()
        if not self.clients:
            self._stage(1, False, "لا يوجد حساب متصل — توقف")
            return

        # ═══ المرحلة 2: تجهيز البوتات ═══
        self._stage(2, False, "جاري تجهيز البوتات...")
        await self._prepare_all_bots(force=True)
        self.last_prepare_time = time.time()

        # ═══ بدء العمال ═══
        self._start_workers()

        # ═══ المرحلة 3: المراقبين ═══
        self._stage(3, False, "جاري إعداد المراقبين...")
        await self._setup_monitors()
        self._stage(3, True, f"المراقبة نشطة ({len(self.channel_monitors)} قناة)")

        heartbeat_task = asyncio.create_task(self._heartbeat_loop())
        reconnect_task = asyncio.create_task(self._monitor_health_loop())

        try:
            while self.is_running:
                current_date = self._current_damascus_date()
                if self._last_date != current_date:
                    self._last_date = current_date
                    self.daily_counts.clear()
                    self.account_sent.clear()
                    self.account_success.clear()
                    self.account_fail.clear()
                    self._stats()
                await asyncio.sleep(3)
        finally:
            heartbeat_task.cancel()
            reconnect_task.cancel()
            for t in list(self._tasks):
                t.cancel()
            for c in list(self.clients.values()):
                try:
                    await c.disconnect()
                except Exception:
                    pass

    # ═══ باقي الدوال مطابقة لنسخة الكمبيوتر ═══
    def _refresh_group_enabled(self, gkey):
        channel, bot, single_use = gkey
        try:
            conn = sqlite3.connect(self.db_path, timeout=10)
            cur = conn.cursor()
            cur.execute("""SELECT id, account_id, channel, bot, keyword, daily_limit,
                                  single_use, button_name, button_name2, regex_pattern,
                                  batch_size, reclick_gift, exclusion_text, enabled
                           FROM links WHERE channel=? AND bot=? AND single_use=?""",
                        (channel, bot, single_use))
            rows = cur.fetchall()
            conn.close()
        except Exception:
            return None
        updated = []
        for row in rows:
            bs = row[10] if row[10] is not None and row[10] >= 1 else 1
            updated.append({
                'id': row[0], 'account_id': row[1], 'channel': row[2], 'bot': row[3],
                'keyword': row[4] or '', 'daily_limit': row[5] or 0,
                'single_use': row[6] or 0, 'button_name': row[7] or '',
                'button_name2': row[8] or '', 'regex_pattern': row[9] or '',
                'batch_size': bs,
                'reclick_gift': row[11] if row[11] is not None else 0,
                'exclusion_text': row[12] or DEFAULT_EXCLUSION_TEXT,
                'enabled': 1 if (row[13] is None or row[13]) else 0,
            })
        self.groups[gkey] = updated
        return updated

    def _is_link_enabled_fresh(self, link):
        try:
            conn = sqlite3.connect(self.db_path, timeout=5)
            cur = conn.cursor()
            cur.execute("SELECT enabled FROM links WHERE id=?", (link['id'],))
            row = cur.fetchone()
            conn.close()
            return bool(row and row[0])
        except Exception:
            return bool(link.get('enabled', 1))

    async def _setup_monitors(self):
        for channel, links in self.links_by_channel.items():
            enabled_here = [l for l in links if l.get('enabled', 1)]
            if not enabled_here:
                continue
            linked_accs = [l['account_id'] for l in enabled_here if l['account_id'] in self.clients]
            if not linked_accs:
                continue
            linked_accs.sort(key=lambda a: self.account_speed.get(a, 999))
            for cand in linked_accs:
                client = self.clients.get(cand)
                if not client:
                    continue
                try:
                    entity = await resolve_channel_entity(client, channel)
                    self.channel_monitors[channel] = cand
                    await self._attach_channel_listener(channel, cand, entity)
                    break
                except Exception as e:
                    self._status(f"فشل الوصول للقناة {channel}: {e}")
            await asyncio.sleep(0.2)

    async def _attach_channel_listener(self, channel, acc_id, entity):
        client = self.clients.get(acc_id)
        if not client:
            return
        @client.on(events.NewMessage(chats=entity))
        async def handler(event, ch=channel, mon_acc=acc_id):
            if not self.is_running:
                return
            if self.channel_monitors.get(ch) != mon_acc:
                return
            msg_key = f"{event.chat_id}_{event.id}"
            if msg_key in self.seen_messages:
                return
            self.seen_messages.add(msg_key)
            if len(self.seen_messages) > 5000:
                self.seen_messages = set(list(self.seen_messages)[-2500:])
            self._on_message(ch, event.raw_text or "")

    def _on_message(self, channel, text):
        if not text.strip():
            return
        links = self.links_by_channel.get(channel, [])
        if not links:
            return
        enabled_links = [l for l in links if self._is_link_enabled_fresh(l)]
        if not enabled_links:
            self._status(f"⏸ رسالة في {channel} لكن الروابط متوقفة")
            return
        self._status(f"📩 رسالة في {channel} (طول {len(text)})")
        all_codes = []
        for link in enabled_links:
            all_codes.extend(extract_codes(text, link.get('regex_pattern', '')))
        codes = list(dict.fromkeys(all_codes))
        if not codes:
            self._status("⚠️ لم يُستخرج أي كود")
            return
        self._status(f"✓ استُخرج {len(codes)} كود")
        matched = [l for l in enabled_links if message_matches_keywords(text, l.get('keyword', ''))]
        if not matched:
            self._status("⚠️ كلمة مفتاحية غير مطابقة")
            return
        exclusions = {l['exclusion_text'].strip() for l in matched if l.get('exclusion_text', '').strip()}
        if exclusions and any(ex in text for ex in exclusions):
            self._status("⚠️ مستبعدة")
            return
        self._enqueue(channel, codes, matched)

    def _enqueue(self, channel, codes, links):
        groups_in_msg = defaultdict(list)
        for link in links:
            gkey = (channel, link['bot'], link['single_use'])
            groups_in_msg[gkey].append(link)
        for gkey, _ in groups_in_msg.items():
            if gkey not in self.group_pools:
                self.group_pools[gkey] = deque()
                self.group_events[gkey] = asyncio.Event()
            q = self.group_pools[gkey]
            single_use = gkey[2]
            added = 0
            for code in codes:
                if single_use and (code in self.single_redeemed or code in self.single_in_flight):
                    continue
                if code not in q:
                    q.append(code)
                    added += 1
            if added:
                self.group_events[gkey].set()
                self._status(f"✓ أُضيف {added} كود لطابور {gkey[1]}")
                if self.workers_started and gkey not in self.group_worker_active:
                    self.group_worker_active.add(gkey)
                    self.spawn(self._group_wave_worker(gkey))

    def _start_workers(self):
        if self.workers_started:
            return
        self.workers_started = True
        for gkey in list(self.groups.keys()):
            if gkey not in self.group_worker_active:
                self.group_worker_active.add(gkey)
                self.spawn(self._group_wave_worker(gkey))

    def _get_available_links(self, gkey):
        channel, bot, single_use = gkey
        fresh = self._refresh_group_enabled(gkey) or self.groups.get(gkey, [])
        avail, reasons = [], []
        for link in fresh:
            if not link.get('enabled', 1):
                continue
            acc_id = link['account_id']
            if acc_id not in self.clients:
                reasons.append(f"{acc_id}: غير متصل")
                continue
            if acc_id in self.busy_accounts:
                continue
            if self._daily_limit_reached(acc_id, bot, link['daily_limit']):
                reasons.append(f"{acc_id}: حد يومي")
                continue
            if single_use and self._in_cooldown(acc_id, bot):
                reasons.append(f"{acc_id}: استبعاد 24 ساعة")
                continue
            avail.append(link)
        return avail, reasons

    async def _group_wave_worker(self, gkey):
        channel, bot, single_use = gkey
        q = self.group_pools[gkey]
        ev = self.group_events[gkey]
        if bot.strip('@').lower() == channel.strip('@').lower():
            return
        while self.is_running:
            try:
                if not q:
                    ev.clear()
                    try:
                        await asyncio.wait_for(ev.wait(), timeout=0.5)
                    except asyncio.TimeoutError:
                        pass
                    continue
                avail_links, _ = self._get_available_links(gkey)
                if not avail_links:
                    await asyncio.sleep(1.0)
                    continue
                assignments = []
                if not single_use:
                    batch_size = min(l['batch_size'] for l in avail_links)
                    wave_codes = []
                    while q and len(wave_codes) < batch_size:
                        wave_codes.append(q.popleft())
                    if not wave_codes:
                        continue
                    assignments = [(l, list(wave_codes)) for l in avail_links]
                else:
                    popped = []
                    total_needed = sum(l['batch_size'] for l in avail_links)
                    while q and len(popped) < total_needed:
                        c = q.popleft()
                        if c in self.single_redeemed or c in self.single_in_flight:
                            continue
                        popped.append(c)
                    if not popped:
                        continue
                    idx = 0
                    for l in avail_links:
                        acc_codes = []
                        while len(acc_codes) < l['batch_size'] and idx < len(popped):
                            c = popped[idx]
                            idx += 1
                            self.single_in_flight.add(c)
                            acc_codes.append(c)
                        if acc_codes:
                            assignments.append((l, acc_codes))
                if not assignments:
                    await asyncio.sleep(0.3)
                    continue
                for l, _ in assignments:
                    self.busy_accounts.add(l['account_id'])
                start_gate = asyncio.Event()
                all_ready = asyncio.Event()
                ready_count = [0]
                def mark_ready():
                    ready_count[0] += 1
                    if ready_count[0] >= len(assignments):
                        all_ready.set()
                async def coordinator():
                    try:
                        await asyncio.wait_for(all_ready.wait(), timeout=0.8)
                    except asyncio.TimeoutError:
                        pass
                    start_gate.set()
                coord_task = asyncio.create_task(coordinator())
                tasks = [self._account_wave_send(l, codes, start_gate, mark_ready, gkey)
                         for l, codes in assignments]
                try:
                    results = await asyncio.gather(*tasks, return_exceptions=True)
                finally:
                    coord_task.cancel()
                    for l, _ in assignments:
                        self.busy_accounts.discard(l['account_id'])
                    if single_use:
                        for _, codes in assignments:
                            for c in codes:
                                self.single_in_flight.discard(c)
                for res in results:
                    if isinstance(res, Exception):
                        continue
                    acc_link, sent_map = res
                    acc_id = acc_link['account_id']
                    had_success = False
                    for code, txt in sent_map:
                        if self._process_result(acc_id, bot, code, txt, channel, acc_link):
                            had_success = True
                    if single_use and had_success:
                        self._set_cooldown(acc_id, bot)
            except asyncio.CancelledError:
                return
            except Exception:
                await asyncio.sleep(0.5)

    async def _get_bot_entity(self, client, acc_id, bot):
        key = (acc_id, bot)
        if key in self._bot_entities:
            return self._bot_entities[key]
        try:
            ent = await client.get_entity(bot)
            self._bot_entities[key] = ent
            return ent
        except Exception:
            return None

    async def _account_wave_send(self, link, codes, start_gate, mark_ready, gkey):
        channel, bot, single_use = gkey
        acc_id = link['account_id']
        client = self.clients.get(acc_id)
        if not client:
            mark_ready()
            return link, [(c, "الحساب غير متصل") for c in codes]
        reclick = link['reclick_gift']
        btn1 = link['button_name']
        btn2 = link['button_name2']
        daily_limit = link['daily_limit']
        sent_map = []
        try:
            bot_entity = await self._get_bot_entity(client, acc_id, bot)
            if bot_entity is None:
                mark_ready()
                return link, [(c, "تعذر الوصول للبوت") for c in codes]
            mark_ready()
            await start_gate.wait()
            if not reclick:
                after_id = await get_last_message_id(client, bot_entity)
                sent_codes = []
                for code in codes:
                    if daily_limit > 0 and self._daily_limit_reached(acc_id, bot, daily_limit):
                        break
                    try:
                        await client.send_message(bot_entity, code)
                        sent_codes.append(code)
                        await asyncio.sleep(SEND_INTERVAL_SEC)
                    except FloodWaitError as e:
                        sent_map.append((code, f"حظر {e.seconds}s"))
                        await asyncio.sleep(min(e.seconds, 30))
                    except Exception as e:
                        sent_map.append((code, str(e)))
                if sent_codes:
                    responses = await self._collect_responses(client, bot_entity, after_id,
                                                              len(sent_codes), RESPONSE_TIMEOUT_SEC)
                    for i, c in enumerate(sent_codes):
                        txt = responses[i] if i < len(responses) else ""
                        sent_map.append((c, txt))
            else:
                for code in codes:
                    await self._open_gift_prompt(client, bot_entity, btn1, btn2)
                    after_id = await get_last_message_id(client, bot_entity)
                    try:
                        await client.send_message(bot_entity, code)
                        msgs = await wait_new_messages(client, bot_entity, after_id,
                                                       RESPONSE_TIMEOUT_SEC, RESPONSE_POLL_SEC)
                        txt = "\n".join((m.text or "") for m in reversed(msgs)) if msgs else ""
                        sent_map.append((code, txt))
                    except Exception as e:
                        sent_map.append((code, str(e)))
        except Exception as e:
            for c in codes:
                if not any(x[0] == c for x in sent_map):
                    sent_map.append((c, str(e)))
        return link, sent_map

    async def _open_gift_prompt(self, client, bot_entity, btn1, btn2):
        try:
            msgs = await client.get_messages(bot_entity, limit=3)
            inc = [m for m in msgs if not m.out]
            msg = inc[0] if inc else None
        except Exception:
            msg = None
        btn = find_button(msg, btn1, None) if msg else None
        if not btn and msg:
            btn = find_gift_button(msg, btn1)
        if btn and msg:
            try:
                await msg.click(text=btn)
                await asyncio.sleep(0.3)
                if btn2 and btn2.strip():
                    msgs3 = await client.get_messages(bot_entity, limit=2)
                    inc3 = [m for m in msgs3 if not m.out]
                    if inc3:
                        b2 = find_button(inc3[0], btn2, None)
                        if b2:
                            await inc3[0].click(text=b2)
                            await asyncio.sleep(0.3)
                return True
            except Exception:
                return False
        return False

    async def _collect_responses(self, client, bot_entity, after_id, expected, timeout):
        responses = []
        current_id = after_id
        deadline = time.time() + timeout
        no_new = 0
        while time.time() < deadline and len(responses) < expected:
            try:
                msgs = await client.get_messages(bot_entity, limit=RESPONSE_FETCH_LIMIT)
                new_msgs = [m for m in msgs if (not m.out) and m.id > current_id]
                if new_msgs:
                    new_msgs.sort(key=lambda m: m.id)
                    for m in new_msgs:
                        responses.append(m.text or "")
                        current_id = m.id
                    no_new = 0
                    if len(responses) >= expected:
                        break
                else:
                    no_new += 1
                    if responses and no_new >= RESPONSE_IDLE_TICKS:
                        break
                    if not responses and no_new >= 15:
                        break
                await asyncio.sleep(RESPONSE_POLL_SEC)
            except Exception:
                await asyncio.sleep(RESPONSE_POLL_SEC)
        return responses

    def _process_result(self, acc_id, bot, code, txt, channel, link=None):
        acc_name = self.accounts_info.get(acc_id, {}).get('name', str(acc_id))
        damascus_time = (datetime.now(timezone.utc) + timedelta(hours=DAMASCUS_OFFSET_HOURS)).strftime("%H:%M:%S")
        success = (not is_failure_response(txt)) and is_success_response(txt)
        single_use = bool(link.get('single_use', 0)) if link else False
        if success:
            result = "success"
            self.daily_counts[(acc_id, bot)] = self.daily_counts.get((acc_id, bot), 0) + 1
            self.account_success[acc_id] += 1
            if single_use:
                self.single_redeemed.add(code)
        else:
            result = "فشل"
            self.account_fail[acc_id] += 1
        self.account_sent[acc_id] += 1
        self._new_log(acc_name, channel, bot, code, damascus_time, result, txt or "")
        self.spawn(self._save_log(acc_id, channel, bot, code, result, txt or ""))
        self._stats()
        self._acc_status()
        return success

    async def _save_log(self, acc_id, channel, bot, code, result, reply):
        try:
            await asyncio.to_thread(self._save_log_sync, acc_id, channel, bot, code, result, reply)
        except Exception:
            pass

    def _save_log_sync(self, acc_id, channel, bot, code, result, reply):
        try:
            conn = sqlite3.connect(self.db_path, timeout=30)
            cur = conn.cursor()
            utc_now = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S")
            cur.execute("INSERT INTO gift_logs (account_id, bot, channel, code, result, reply, timestamp) "
                        "VALUES (?, ?, ?, ?, ?, ?, ?)",
                        (acc_id, bot, channel, code, result, reply, utc_now))
            conn.commit()
            conn.close()
        except Exception:
            pass

    def _daily_limit_reached(self, acc_id, bot, limit):
        if not limit or limit == 0:
            return False
        return self.daily_counts.get((acc_id, bot), 0) >= limit

    async def _prepare_all_bots(self, force=False):
        semaphore = asyncio.Semaphore(8)
        unique_bots = set((l['account_id'], l['bot']) for l in self.links_by_id.values()
                          if l.get('enabled', 1))
        tasks = []
        for acc_id, bot in unique_bots:
            if acc_id not in self.clients:
                continue
            link = next((l for l in self.links_by_id.values()
                         if l['account_id'] == acc_id and l['bot'] == bot and l.get('enabled', 1)), None)
            if link:
                tasks.append(self._prepare_with_limit(semaphore, acc_id, bot,
                                                      link['button_name'], link['button_name2']))
        if not tasks:
            self._stage(2, False, "لا بوتات لتجهيزها")
            return
        results = await asyncio.gather(*tasks, return_exceptions=True)
        ok = sum(1 for r in results if r is True)
        self._stage(2, True, f"جاهز {ok}/{len(results)}")

    async def _prepare_with_limit(self, sem, acc_id, bot, btn1, btn2):
        async with sem:
            try:
                return await self._prepare_one_bot(acc_id, bot, btn1, btn2)
            except Exception:
                return False

    async def _prepare_one_bot(self, acc_id, bot, btn1, btn2):
        key = (acc_id, bot)
        if key in self.prepare_in_progress:
            return False
        if key in self.bot_prepared and (time.time() - self.bot_prepared[key] < HEARTBEAT_INTERVAL):
            return True
        self.prepare_in_progress.add(key)
        try:
            client = self.clients.get(acc_id)
            if not client:
                return False
            bot_entity = await self._get_bot_entity(client, acc_id, bot)
            if not bot_entity:
                return False
            after = await get_last_message_id(client, bot_entity)
            await client.send_message(bot_entity, '/start')
            msgs = await wait_new_messages(client, bot_entity, after, timeout=3.5)
            if not msgs:
                return False
            msg = msgs[0]
            btn1_text = find_button(msg, btn1, None) or find_gift_button(msg, btn1)
            if btn1_text:
                await msg.click(text=btn1_text)
                await asyncio.sleep(0.5)
                if btn2 and btn2.strip():
                    msgs3 = await client.get_messages(bot_entity, limit=3)
                    inc3 = [m for m in msgs3 if not m.out]
                    if inc3:
                        btn2_text = find_button(inc3[0], btn2, None)
                        if btn2_text:
                            await inc3[0].click(text=btn2_text)
                            await asyncio.sleep(0.5)
                self.bot_prepared[key] = time.time()
                return True
            return False
        except Exception:
            return False
        finally:
            self.prepare_in_progress.discard(key)

    async def _heartbeat_loop(self):
        while self.is_running:
            try:
                await asyncio.sleep(30)
                if time.time() - self.last_prepare_time >= HEARTBEAT_INTERVAL:
                    await self._prepare_all_bots(force=True)
                    self.last_prepare_time = time.time()
            except asyncio.CancelledError:
                return
            except Exception:
                pass

    async def _monitor_health_loop(self):
        while self.is_running:
            try:
                await asyncio.sleep(10)
                for acc_id, client in list(self.clients.items()):
                    if not client.is_connected():
                        try:
                            await client.connect()
                        except Exception:
                            pass
                self._acc_status()
            except asyncio.CancelledError:
                return
            except Exception:
                await asyncio.sleep(5)


# ══════════════════════════════════════════════════════════════
# تطبيق Kivy الرئيسي
# ══════════════════════════════════════════════════════════════
class GiftBotApp(App):
    def __init__(self, **kwargs):
        super().__init__(**kwargs)
        self.db_path = os.path.join(self.user_data_dir, 'gift_bot.db')
        self.conn = None
        self.cur = None
        self.monitor = None
        self.login_threads = {}
        self.status_text = ""

    def build(self):
        Window.clearcolor = (0.08, 0.09, 0.12, 1)
        self.init_db()

        root = BoxLayout(orientation='vertical')

        self.status_bar = Label(
            text="جاهز", size_hint_y=None, height=30,
            color=(0.2, 0.9, 0.2, 1), halign='right', valign='middle',
            text_size=(Window.width, None)
        )
        self.status_bar.bind(size=lambda *a: setattr(self.status_bar, 'text_size', (self.status_bar.width, None)))
        self.stats_bar = Label(
            text="", size_hint_y=None, height=25,
            color=(0.6, 0.6, 0.6, 1), halign='right', valign='middle',
            text_size=(Window.width, None)
        )
        self.stats_bar.bind(size=lambda *a: setattr(self.stats_bar, 'text_size', (self.stats_bar.width, None)))

        self.tabs = TabbedPanel(do_default_tab=False)
        self.tabs.add_widget(self._build_accounts_tab())
        self.tabs.add_widget(self._build_links_tab())
        self.tabs.add_widget(self._build_stages_tab())
        self.tabs.add_widget(self._build_logs_tab())
        root.add_widget(self.tabs)
        root.add_widget(self.status_bar)
        root.add_widget(self.stats_bar)

        Clock.schedule_interval(lambda dt: self._refresh_logs(), 3)
        return root

    # ═══ قاعدة البيانات ═══
    def init_db(self):
        self.conn = sqlite3.connect(self.db_path, timeout=30, check_same_thread=False)
        self.cur = self.conn.cursor()
        self.cur.execute("PRAGMA journal_mode=WAL;")
        self.cur.execute('''CREATE TABLE IF NOT EXISTS accounts (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT UNIQUE, phone TEXT, status TEXT DEFAULT "غير متصل")''')
        self.cur.execute('''CREATE TABLE IF NOT EXISTS links (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            account_id INTEGER, channel TEXT, bot TEXT,
            keyword TEXT, daily_limit INTEGER, single_use INTEGER DEFAULT 0,
            button_name TEXT DEFAULT "", button_name2 TEXT DEFAULT "",
            regex_pattern TEXT DEFAULT "", batch_size INTEGER DEFAULT 1,
            reclick_gift INTEGER DEFAULT 0, exclusion_text TEXT DEFAULT "تم استبدال",
            enabled INTEGER DEFAULT 1)''')
        self.cur.execute('''CREATE TABLE IF NOT EXISTS gift_logs (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            account_id INTEGER, bot TEXT, channel TEXT, code TEXT,
            result TEXT, reply TEXT, timestamp DATETIME DEFAULT CURRENT_TIMESTAMP)''')
        self.conn.commit()

    def _ui_callback(self, kind, data):
        def apply(dt):
            if kind == 'status':
                self.status_bar.text = data
            elif kind == 'stage':
                n, complete, msg = data
                icon = "✅" if complete else "⏳"
                lbl = getattr(self, f'stage{n}_lbl', None)
                if lbl:
                    lbl.text = f"المرحلة {n}: {icon} {msg}"
            elif kind == 'log':
                acc, ch, bot, code, tm, res, rep = data
                self._add_log(acc, ch, bot, code, tm, res, rep)
            elif kind == 'accounts':
                self._update_accounts(data)
            elif kind == 'stats':
                s = data
                self.stats_bar.text = f"متصل: {s['connected']}/{s['total']} | طابور: {s['pool_size']}"
        Clock.schedule_once(apply, 0)

    # ═══ تبويب الحسابات ═══
    def _build_accounts_tab(self):
        tab = TabbedPanelItem(text="1. الحسابات")
        layout = BoxLayout(orientation='vertical', padding=8, spacing=6)

        form = GridLayout(cols=2, size_hint_y=None, height=140, spacing=4)
        form.add_widget(Label(text="الاسم:", halign='right'))
        self.acc_name_in = TextInput(hint_text="اسم الحساب", size_hint_y=None, height=40)
        form.add_widget(self.acc_name_in)
        form.add_widget(Label(text="الهاتف:", halign='right'))
        self.acc_phone_in = TextInput(hint_text="+963XXXXXXXXX", size_hint_y=None, height=40)
        form.add_widget(self.acc_phone_in)
        layout.add_widget(form)

        btn_add = Button(text="➕ حفظ الحساب (يرسل OTP تلقائياً)", size_hint_y=None, height=45,
                         background_color=(0.2, 0.7, 0.2, 1))
        btn_add.bind(on_press=self._add_account)
        layout.add_widget(btn_add)

        self.accounts_box = BoxLayout(orientation='vertical', size_hint_y=None, spacing=4)
        self.accounts_box.bind(minimum_height=self.accounts_box.setter('height'))
        scroll = ScrollView()
        scroll.add_widget(self.accounts_box)
        layout.add_widget(scroll)
        tab.add_widget(layout)
        self.accounts_box_ref = self.accounts_box
        return tab

    def _add_account(self, *a):
        name = self.acc_name_in.text.strip()
        phone = self.acc_phone_in.text.strip()
        if not name or not phone:
            self._toast("أكمل الحقول")
            return
        try:
            self.cur.execute("INSERT INTO accounts (name, phone) VALUES (?,?)", (name, phone))
            self.conn.commit()
            new_id = self.cur.lastrowid
            self.acc_name_in.text = ""
            self.acc_phone_in.text = ""
            self._refresh_accounts()
            self._toast(f"⏳ إرسال رمز التحقق للحساب {name}...")
            Clock.schedule_once(lambda dt: self._login_account(new_id, name, phone), 0.2)
        except sqlite3.IntegrityError:
            self._toast("الاسم موجود مسبقاً")

    def _refresh_accounts(self):
        self.accounts_box.clear_widgets()
        self.cur.execute("SELECT id, name, phone, status FROM accounts ORDER BY name")
        for acc_id, name, phone, status in self.cur.fetchall():
            self._add_account_row(acc_id, name, phone, status)

    def _add_account_row(self, acc_id, name, phone, status):
        row = BoxLayout(size_hint_y=None, height=55, spacing=4)
        lbl = Label(text=f"{name}\n{phone}  |  {status}", size_hint_x=0.55, halign='right', valign='middle')
        lbl.bind(size=lambda w, *a: setattr(w, 'text_size', (w.width, None)))
        row.add_widget(lbl)

        if "متصل" in status:
            btn = Button(text="تسجيل خروج", size_hint_x=0.22,
                         background_color=(0.8, 0.2, 0.2, 1))
            btn.bind(on_press=lambda _, aid=acc_id: self._logout_account(aid))
        else:
            btn = Button(text="تسجيل الدخول", size_hint_x=0.22,
                         background_color=(0.2, 0.7, 0.2, 1))
            btn.bind(on_press=lambda _, aid=acc_id, nm=name, ph=phone: self._login_account(aid, nm, ph))
        row.add_widget(btn)

        btn_del = Button(text="🗑 حذف", size_hint_x=0.23,
                         background_color=(0.4, 0.4, 0.4, 1))
        btn_del.bind(on_press=lambda _, aid=acc_id, nm=name: self._delete_account(aid, nm))
        row.add_widget(btn_del)
        self.accounts_box.add_widget(row)

    def _update_accounts(self, data):
        # تحديث عمود المرسل/النجاح
        for acc_id, info in [(d['id'], d) for d in data]:
            for child in self.accounts_box.children:
                if isinstance(child, BoxLayout) and child.children:
                    lbl = child.children[-1]
                    if isinstance(lbl, Label):
                        pass
        # بسيطة: نعتمد على تحديثات الحالة من callback
        pass

    def _login_account(self, acc_id, name, phone):
        if acc_id in self.login_threads and self.login_threads[acc_id].is_alive():
            self._toast("قيد التنفيذ")
            return
        t = LoginThread(
            phone, f"session_{acc_id}",
            on_otp=lambda msg: Clock.schedule_once(lambda dt: self._ask_otp(acc_id, name), 0),
            on_pass=lambda: Clock.schedule_once(lambda dt: self._ask_pass(acc_id), 0),
            on_success=lambda: Clock.schedule_once(lambda dt: self._on_login_ok(acc_id), 0),
            on_fail=lambda err: Clock.schedule_once(lambda dt: self._on_login_fail(acc_id, err), 0),
        )
        self.login_threads[acc_id] = t
        t.start()

    def _ask_otp(self, acc_id, name):
        t = self.login_threads.get(acc_id)
        if not t:
            return
        inp = TextInput(hint_text="رمز OTP", multiline=False, size_hint_y=None, height=40)
        box = BoxLayout(orientation='vertical', padding=10, spacing=8)
        box.add_widget(Label(text=f"أدخل رمز التحقق للحساب {name}"))
        box.add_widget(inp)
        btns = BoxLayout(size_hint_y=None, height=45, spacing=6)
        b_ok = Button(text="تأكيد", background_color=(0.2, 0.7, 0.2, 1))
        b_cancel = Button(text="إلغاء", background_color=(0.8, 0.2, 0.2, 1))
        btns.add_widget(b_ok)
        btns.add_widget(b_cancel)
        box.add_widget(btns)
        popup = Popup(title="رمز التحقق", content=box, size_hint=(0.9, 0.45))
        b_ok.bind(on_press=lambda *a: (t.submit_otp(inp.text), popup.dismiss()))
        b_cancel.bind(on_press=lambda *a: (t.cancel(), popup.dismiss()))
        popup.open()

    def _ask_pass(self, acc_id):
        t = self.login_threads.get(acc_id)
        if not t:
            return
        inp = TextInput(hint_text="كلمة مرور التحقق بخطوتين", password=True,
                        multiline=False, size_hint_y=None, height=40)
        box = BoxLayout(orientation='vertical', padding=10, spacing=8)
        box.add_widget(Label(text="كلمة مرور 2FA"))
        box.add_widget(inp)
        btns = BoxLayout(size_hint_y=None, height=45, spacing=6)
        b_ok = Button(text="تأكيد", background_color=(0.2, 0.7, 0.2, 1))
        b_cancel = Button(text="إلغاء", background_color=(0.8, 0.2, 0.2, 1))
        btns.add_widget(b_ok)
        btns.add_widget(b_cancel)
        box.add_widget(btns)
        popup = Popup(title="تحقق بخطوتين", content=box, size_hint=(0.9, 0.45))
        b_ok.bind(on_press=lambda *a: (t.submit_password(inp.text), popup.dismiss()))
        b_cancel.bind(on_press=lambda *a: (t.cancel(), popup.dismiss()))
        popup.open()

    def _on_login_ok(self, acc_id):
        self.cur.execute("UPDATE accounts SET status='متصل ✅' WHERE id=?", (acc_id,))
        self.conn.commit()
        self._refresh_accounts()
        self._toast("✅ تم تسجيل الدخول")

    def _on_login_fail(self, acc_id, err):
        self.cur.execute("UPDATE accounts SET status='فشل ❌' WHERE id=?", (acc_id,))
        self.conn.commit()
        self._refresh_accounts()
        self._toast(f"❌ فشل: {err}")

    def _logout_account(self, acc_id):
        self.cur.execute("UPDATE accounts SET status='غير متصل' WHERE id=?", (acc_id,))
        self.conn.commit()
        self._refresh_accounts()

    def _delete_account(self, acc_id, name):
        self.cur.execute("DELETE FROM links WHERE account_id=?", (acc_id,))
        self.cur.execute("DELETE FROM gift_logs WHERE account_id=?", (acc_id,))
        self.cur.execute("DELETE FROM accounts WHERE id=?", (acc_id,))
        self.conn.commit()
        self._refresh_accounts()
        self._toast(f"🗑 حذف الحساب: {name}")

    # ═══ تبويب الروابط ═══
    def _build_links_tab(self):
        tab = TabbedPanelItem(text="2. القنوات والبوتات")
        layout = BoxLayout(orientation='vertical', padding=8, spacing=6)

        form = GridLayout(cols=2, size_hint_y=None, height=450, spacing=4)
        self.link_inputs = {}

        def add_row(label, widget):
            form.add_widget(Label(text=label, halign='right', text_size=(150, None)))
            form.add_widget(widget)
            return widget

        self.link_inputs['channel'] = add_row("القناة:", TextInput(hint_text="@channel أو رابط"))
        self.link_inputs['bot'] = add_row("البوت:", TextInput(hint_text="@bot"))
        self.link_inputs['button_name'] = add_row("زر الهدية 1:", TextInput(hint_text="اتركه فارغاً للبحث عن 🎁"))
        self.link_inputs['button_name2'] = add_row("زر الهدية 2:", TextInput())
        self.link_inputs['regex_pattern'] = add_row("Regex:", TextInput(hint_text="مثال: al_haiba_ichancy_bot-[A-Za-z0-9]{6,12}"))
        self.link_inputs['keyword'] = add_row("كلمات مفتاحية:", TextInput(hint_text="فارغ = افتراضي | * = الكل"))
        self.link_inputs['exclusion_text'] = add_row("نص الاستبعاد:", TextInput(text=DEFAULT_EXCLUSION_TEXT))
        self.link_inputs['batch_size'] = add_row("الدفعة:", TextInput(text="1", input_filter='int'))
        self.link_inputs['daily_limit'] = add_row("الحد اليومي:", TextInput(text="0", input_filter='int'))
        self.link_inputs['account_id'] = add_row("ID الحساب:", TextInput(hint_text="رقم ID الحساب", input_filter='int'))

        # خيارات checkbox
        chk_row = BoxLayout(size_hint_y=None, height=40)
        chk_row.add_widget(Label(text="لمرة واحدة", halign='right'))
        self.single_cb = CheckBox()
        chk_row.add_widget(self.single_cb)
        chk_row.add_widget(Label(text="إعادة النقر قبل كل كود"))
        self.reclick_cb = CheckBox()
        chk_row.add_widget(self.reclick_cb)
        form.add_widget(Label(text="خيارات:"))
        form.add_widget(chk_row)
        layout.add_widget(form)

        btn_save = Button(text="💾 حفظ الرابط", size_hint_y=None, height=45,
                          background_color=(0.2, 0.5, 0.8, 1))
        btn_save.bind(on_press=self._add_link)
        layout.add_widget(btn_save)

        self.links_box = BoxLayout(orientation='vertical', size_hint_y=None, spacing=4)
        self.links_box.bind(minimum_height=self.links_box.setter('height'))
        scroll = ScrollView()
        scroll.add_widget(self.links_box)
        layout.add_widget(scroll)
        tab.add_widget(layout)
        return tab

    def _add_link(self):
        try:
            ch = clean_channel_name(self.link_inputs['channel'].text.strip())
            bot = clean_bot_name(self.link_inputs['bot'].text.strip())
            acc_id = int(self.link_inputs['account_id'].text.strip() or 0)
            if not ch or not bot or not acc_id:
                self._toast("أدخل القناة والبوت و ID الحساب")
                return
            batch = int(self.link_inputs['batch_size'].text or 1) or 1
            daily = int(self.link_inputs['daily_limit'].text or 0)
            self.cur.execute("""INSERT INTO links
                (account_id, channel, bot, button_name, button_name2, regex_pattern,
                 keyword, exclusion_text, batch_size, daily_limit, single_use, reclick_gift, enabled)
                VALUES (?,?,?,?,?,?,?,?,?,?,?,?,1)""",
                (acc_id, ch, bot,
                 self.link_inputs['button_name'].text.strip(),
                 self.link_inputs['button_name2'].text.strip(),
                 self.link_inputs['regex_pattern'].text.strip(),
                 self.link_inputs['keyword'].text.strip(),
                 self.link_inputs['exclusion_text'].text.strip() or DEFAULT_EXCLUSION_TEXT,
                 batch, daily,
                 1 if self.single_cb.active else 0,
                 1 if self.reclick_cb.active else 0))
            self.conn.commit()
            self._toast("✅ تم حفظ الرابط")
            self._refresh_links()
        except Exception as e:
            self._toast(f"خطأ: {e}")

    def _refresh_links(self):
        self.links_box.clear_widgets()
        self.cur.execute("""SELECT id, account_id, channel, bot, batch_size, daily_limit,
                                   single_use, enabled FROM links ORDER BY id""")
        for lid, acc_id, ch, bot, batch, daily, single, enabled in self.cur.fetchall():
            row = BoxLayout(size_hint_y=None, height=55, spacing=4)
            lbl = Label(text=f"{ch} → {bot}\nحساب:{acc_id} | دفعة:{batch} | حد:{daily} | single:{single}",
                        size_hint_x=0.55, halign='right', valign='middle')
            lbl.bind(size=lambda w, *a: setattr(w, 'text_size', (w.width, None)))
            row.add_widget(lbl)
            btn_toggle = Button(text="✅" if enabled else "⏸", size_hint_x=0.15,
                                background_color=(0.2, 0.7, 0.2, 1) if enabled else (0.4, 0.4, 0.4, 1))
            btn_toggle.bind(on_press=lambda _, x=lid, en=enabled: self._toggle_link(x, en))
            row.add_widget(btn_toggle)
            btn_del = Button(text="🗑", size_hint_x=0.15,
                             background_color=(0.8, 0.2, 0.2, 1))
            btn_del.bind(on_press=lambda _, x=lid: self._delete_link(x))
            row.add_widget(btn_del)
            self.links_box.add_widget(row)

    def _toggle_link(self, lid, current_enabled):
        new = 0 if current_enabled else 1
        self.cur.execute("UPDATE links SET enabled=? WHERE id=?", (new, lid))
        self.conn.commit()
        self._refresh_links()
        self._toast("✅ تم التفعيل" if new else "⏸ تم الإيقاف")

    def _delete_link(self, lid):
        self.cur.execute("DELETE FROM links WHERE id=?", (lid,))
        self.conn.commit()
        self._refresh_links()

    # ═══ تبويب المراحل ═══
    def _build_stages_tab(self):
        tab = TabbedPanelItem(text="3. المراحل")
        layout = BoxLayout(orientation='vertical', padding=10, spacing=8)

        btns = BoxLayout(size_hint_y=None, height=50, spacing=6)
        btn_start = Button(text="▶ تشغيل", background_color=(0.2, 0.7, 0.2, 1))
        btn_start.bind(on_press=self._start_monitoring)
        btn_stop = Button(text="⏹ إيقاف", background_color=(0.8, 0.2, 0.2, 1))
        btn_stop.bind(on_press=self._stop_monitoring)
        btns.add_widget(btn_start)
        btns.add_widget(btn_stop)
        layout.add_widget(btns)

        self.stage1_lbl = Label(text="المرحلة 1: لم تبدأ", size_hint_y=None, height=30)
        self.stage2_lbl = Label(text="المرحلة 2: لم تبدأ", size_hint_y=None, height=30)
        self.stage3_lbl = Label(text="المرحلة 3: غير نشطة", size_hint_y=None, height=30)
        layout.add_widget(self.stage1_lbl)
        layout.add_widget(self.stage2_lbl)
        layout.add_widget(self.stage3_lbl)
        tab.add_widget(layout)
        return tab

    def _start_monitoring(self, *a):
        self.monitor = MonitorThread(self.db_path, self._ui_callback)
        self.monitor.start()
        self._toast("⏳ بدء المراقبة...")

    def _stop_monitoring(self, *a):
        if self.monitor:
            self.monitor.stop()
            self.monitor = None
        self._toast("⏹ تم الإيقاف")

    # ═══ تبويب السجل ═══
    def _build_logs_tab(self):
        tab = TabbedPanelItem(text="4. سجل النتائج")
        layout = BoxLayout(orientation='vertical', padding=8, spacing=6)

        top = BoxLayout(size_hint_y=None, height=45, spacing=6)
        btn_export = Button(text="📥 تصدير CSV", background_color=(0.2, 0.5, 0.8, 1))
        btn_export.bind(on_press=self._export_csv)
        btn_clear = Button(text="🗑 حذف السجل", background_color=(0.8, 0.2, 0.2, 1))
        btn_clear.bind(on_press=self._clear_logs)
        top.add_widget(btn_export)
        top.add_widget(btn_clear)
        layout.add_widget(top)

        self.logs_box = BoxLayout(orientation='vertical', size_hint_y=None, spacing=2)
        self.logs_box.bind(minimum_height=self.logs_box.setter('height'))
        scroll = ScrollView()
        scroll.add_widget(self.logs_box)
        layout.add_widget(scroll)
        tab.add_widget(layout)
        return tab

    def _add_log(self, acc, ch, bot, code, tm, res, rep):
        color = (0.2, 0.9, 0.2, 1) if res == "success" else (0.9, 0.3, 0.3, 1)
        lbl = Label(
            text=f"{tm} | {acc} → {bot} | {code} | {res} | {rep[:40]}",
            size_hint_y=None, height=28, color=color, halign='right', valign='middle'
        )
        lbl.bind(size=lambda w, *a: setattr(w, 'text_size', (w.width, None)))
        self.logs_box.add_widget(lbl, index=len(self.logs_box.children))
        if len(self.logs_box.children) > 200:
            self.logs_box.remove_widget(self.logs_box.children[-1])

    def _refresh_logs(self):
        pass

    def _clear_logs(self, *a):
        self.cur.execute("DELETE FROM gift_logs")
        self.conn.commit()
        self.logs_box.clear_widgets()
        self._toast("🗑 تم حذف السجل")

    def _export_csv(self, *a):
        path = os.path.join(self.user_data_dir, f"logs_{int(time.time())}.csv")
        self.cur.execute("""SELECT a.name, l.channel, l.bot, l.code, l.timestamp, l.result, l.reply
                            FROM gift_logs l JOIN accounts a ON l.account_id=a.id
                            ORDER BY l.timestamp DESC LIMIT 1000""")
        with open(path, 'w', encoding='utf-8-sig', newline='') as f:
            w = csv.writer(f)
            w.writerow(["الحساب", "القناة", "البوت", "الكود", "الوقت", "النتيجة", "الرد"])
            for row in self.cur.fetchall():
                w.writerow(row)
        self._toast(f"تم التصدير: {path}")

    def _toast(self, msg):
        self.status_bar.text = msg

    def on_stop(self):
        if self.monitor:
            self.monitor.stop()
        if self.conn:
            self.conn.close()


if __name__ == "__main__":
    GiftBotApp().run()
