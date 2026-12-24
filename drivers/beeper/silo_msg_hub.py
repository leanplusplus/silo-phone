#!/usr/bin/env python3
"""Silo Unified Messaging Hub (Beeper Client API v5 Compatible, Stdlib Only).

Fronts Beeper Desktop Local API (default http://127.0.0.1:23373) and merges
Twilio SMS (inbound-only by default: POST /twilio/sms webhook + optional REST
API polling + stdlib SQLite persistence; outbound gated behind --allow-twilio-send)
into the exact JSON schema expected by Pure-Lean `SiloBeeperHttp.lean` and
`drivers/beeper/beeper_usb_proxy.py`.

Pluggable Provider Architecture (designed to retire Beeper Desktop cleanly):
  - MessagingProvider: implemented by BeeperV5Provider (optional, disable with
    --no-beeper) and TwilioSmsProvider; ready for future direct WhatsApp
    (`whatsmeow`) and Signal (`signal-cli` / `libsignal`) providers.
  - CallBridgeProvider: interface stub for future direct WhatsApp / Signal
    voice calls bridged into `drivers/phone/sip_gateway.py` and Silo RTP.

Security & Privacy:
  - Zero pip dependencies (Python 3 stdlib only).
  - Secrets are read strictly from env vars or `--beeper-token-file` (never argv).
  - All `/v1/*` routes (except `/v1/spec` metadata) require Bearer auth checked
    with `hmac.compare_digest`.
  - Server logs never print tokens, Account SIDs, full phone numbers, or SMS bodies.
"""

from __future__ import annotations

import abc
import argparse
import base64
import dataclasses
import datetime
import email.utils
import hashlib
import hmac
import http.server
import json
import os
import re
import secrets
import sqlite3
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from typing import Any, Dict, List, Optional, Tuple

DEFAULT_BIND = "127.0.0.1"
DEFAULT_PORT = 23374
DEFAULT_BEEPER_URL = "http://127.0.0.1:23373"
DEFAULT_BEEPER_TOKEN_FILE = os.path.expanduser("~/.silo/beeper_token")
DEFAULT_TWILIO_ENV_FILE = os.path.expanduser("~/.silo_twilio.env")
DEFAULT_SMS_DB_PATH = os.path.expanduser("~/.silo/sms_inbox.db")
DEFAULT_TWILIO_API_BASE = "https://api.twilio.com"
DEFAULT_TWILIO_POLL_SEC = 5.0
MAX_CHAT_ID_LEN = 48
TWILIO_ACCOUNT_ID = "twilio_sms"
TWIML_EMPTY = '<?xml version="1.0" encoding="UTF-8"?><Response/>'
OUTBOUND_DISABLED_MSG = "twilio outbound SMS disabled (inbound-only mode)"


class TwilioOutboundDisabledError(PermissionError):
    """Raised when outbound Twilio SMS is attempted in default inbound-only mode."""

_DIGITS_RE = re.compile(r"\d+")
_ALNUM_SAFE_RE = re.compile(r"[^A-Za-z0-9]+")


# ---------------------------------------------------------------------------
# Privacy, Auth & Formatting Helpers
# ---------------------------------------------------------------------------

def mask_phone(value: str) -> str:
    """Masks phone numbers to the last 4 digits (`***3680`) for logs & labels."""
    raw = (value or "").strip()
    if not raw:
        return "***"
    digits = "".join(_DIGITS_RE.findall(raw))
    if len(digits) >= 4:
        return f"***{digits[-4:]}"
    if raw.isalpha():
        return raw[:12]
    return "***"


def format_peer_title(peer: str) -> str:
    """Human-readable chat title safe for Silo's 23-char ASCII slot title."""
    raw = (peer or "").strip()
    if not raw:
        return "SMS Unknown"
    if raw.startswith("+") or raw.isdigit():
        digits = "".join(_DIGITS_RE.findall(raw))
        if len(digits) <= 6:
            return f"SMS {digits}"  # Short code (e.g. 2FA sender)
        return f"SMS ***{digits[-4:]}"
    return f"SMS {raw[:18]}"


def normalize_peer_chat_id(peer: str) -> str:
    """Maps a Twilio phone/short-code/alphanumeric sender to a URL-safe `tw_*` ID (<= 48 B)."""
    raw = (peer or "").strip()
    if raw.startswith("+") or (raw and raw.isdigit()):
        digits = "".join(_DIGITS_RE.findall(raw))
        cid = f"tw_{digits[:MAX_CHAT_ID_LEN - 3]}"
    else:
        cleaned = _ALNUM_SAFE_RE.sub("_", raw).strip("_") or "unknown"
        cid = f"tw_s_{cleaned[:MAX_CHAT_ID_LEN - 5]}"
    return cid[:MAX_CHAT_ID_LEN]


def peer_from_recipient(recipient: str) -> str:
    """Normalizes a user-entered SMS recipient to E.164 or short-code string."""
    raw = (recipient or "").strip()
    if not raw:
        raise ValueError("Empty SMS recipient")
    has_plus = raw.startswith("+")
    digits = "".join(_DIGITS_RE.findall(raw))
    if digits and all(ch.isdigit() or ch in "+- ()" for ch in raw):
        if has_plus:
            return f"+{digits}"
        if len(digits) == 10:
            return f"+1{digits}"
        if len(digits) == 11 and digits.startswith("1"):
            return f"+{digits}"
        return digits
    raise ValueError("SMS recipient must be a phone number or short code")


def twilio_ts_to_iso(raw_ts: Optional[str]) -> str:
    """Converts Twilio RFC 2822 timestamps (or ISO timestamps) to UTC ISO 8601."""
    if not raw_ts:
        return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    s = raw_ts.strip()
    if "T" in s and s[0:4].isdigit():
        try:
            iso = s[:-1] + "+00:00" if s.endswith("Z") else s
            dt = datetime.datetime.fromisoformat(iso)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=datetime.timezone.utc)
            return dt.astimezone(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        except ValueError:
            pass
    try:
        dt = email.utils.parsedate_to_datetime(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=datetime.timezone.utc)
        return dt.astimezone(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    except (TypeError, ValueError):
        return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def iso_sort_key(raw_ts: Any) -> float:
    """Parses ISO 8601 UTC/offset timestamps into POSIX seconds for sorting."""
    if not isinstance(raw_ts, str) or not raw_ts.strip():
        return 0.0
    s = raw_ts.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        dt = datetime.datetime.fromisoformat(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=datetime.timezone.utc)
        return dt.timestamp()
    except ValueError:
        return 0.0


def validate_twilio_signature(
    url: str,
    params: Dict[str, str],
    signature: str,
    auth_token: str,
) -> bool:
    """Exact Twilio X-Twilio-Signature HMAC-SHA1 validator (constant-time)."""
    if not url or not signature or not auth_token:
        return False
    payload = url + "".join(f"{k}{params[k]}" for k in sorted(params.keys()))
    digest = hmac.new(
        auth_token.encode("utf-8"),
        payload.encode("utf-8"),
        hashlib.sha1,
    ).digest()
    expected = base64.b64encode(digest).decode("ascii")
    return hmac.compare_digest(expected, signature.strip())


def load_hub_token(token_file: str) -> str:
    """Loads hub Bearer token from BEEPER_TOKEN env var or token file (never argv)."""
    env_tok = os.environ.get("BEEPER_TOKEN", "").strip()
    if env_tok:
        return env_tok
    if token_file and os.path.isfile(token_file):
        with open(token_file, "r", encoding="utf-8") as fh:
            return fh.read().strip()
    return ""


def load_env_file(env_file: str) -> Dict[str, str]:
    """Parses simple KEY=VALUE lines from an env file without mutating os.environ or logging values."""
    result: Dict[str, str] = {}
    if not env_file:
        return result
    expanded = os.path.expanduser(env_file)
    if not os.path.isfile(expanded):
        return result
    try:
        with open(expanded, "r", encoding="utf-8") as fh:
            for raw_line in fh:
                line = raw_line.strip()
                if not line or line.startswith("#"):
                    continue
                if line.startswith("export "):
                    line = line[7:].strip()
                if "=" not in line:
                    continue
                key, val = line.split("=", 1)
                key = key.strip()
                if not key or not re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", key):
                    continue
                val = val.strip()
                if len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"'):
                    val = val[1:-1]
                result[key] = val
    except OSError as exc:
        print(f"[HUB] Warning: could not read env file ({type(exc).__name__})", file=sys.stderr, flush=True)
    return result


def _merged_twilio_env(env_file: Optional[str]) -> Dict[str, str]:
    merged = load_env_file(env_file) if env_file else {}
    for key in (
        "TWILIO_ACCOUNT_SID",
        "TWILIO_CALLER_ID",
        "TWILIO_AUTH_TOKEN",
        "TWILIO_API_KEY_SID",
        "TWILIO_API_KEY_SECRET",
        "TWILIO_WEBHOOK_URL",
    ):
        val = os.environ.get(key, "").strip()
        if val:
            merged[key] = val
    return merged


def load_twilio_webhook_settings(
    webhook_url: str = "",
    env_file: Optional[str] = None,
) -> Tuple[str, str]:
    """Returns `(webhook_url, auth_token)` from explicit args, process env, and optional env file."""
    env = _merged_twilio_env(env_file)
    resolved_url = (webhook_url or env.get("TWILIO_WEBHOOK_URL", "")).strip()
    resolved_auth = env.get("TWILIO_AUTH_TOKEN", "").strip()
    return resolved_url, resolved_auth


def _parse_single_form(raw_body: bytes) -> Dict[str, str]:
    parsed = urllib.parse.parse_qs(raw_body.decode("utf-8", "replace"), keep_blank_values=True)
    return {k: (vals[-1] if vals else "") for k, vals in parsed.items()}


def _redact_url_error(exc: Exception) -> str:
    if isinstance(exc, urllib.error.HTTPError):
        return f"HTTP {exc.code}"
    return type(exc).__name__


def _extract_start_recipient(body: Dict[str, Any]) -> Tuple[str, str]:
    """Extracts (recipient, message_text) from Beeper v5 POST /v1/chats/start body."""
    recip = ""
    user = body.get("user")
    if isinstance(user, dict):
        for key in ("phoneNumber", "email", "username", "id"):
            val = user.get(key)
            if isinstance(val, str) and val.strip():
                recip = val.strip()
                break
    if not recip and isinstance(body.get("recipient"), str):
        recip = body["recipient"].strip()
    msg_text = body.get("messageText")
    if not isinstance(msg_text, str):
        msg_text = body.get("text") if isinstance(body.get("text"), str) else ""
    return recip, msg_text


def _format_beeper_chat_order(chat: Dict[str, Any]) -> Dict[str, Any]:
    """Returns a chat dict with `"id"` first and `"preview"` after depth-3 fields."""
    ordered: Dict[str, Any] = {}
    if "id" in chat:
        ordered["id"] = chat["id"]
    preview = chat.get("preview")
    for k, v in chat.items():
        if k in ("id", "preview"):
            continue
        ordered[k] = v
    if preview is not None:
        ordered["preview"] = preview
    return ordered


# ---------------------------------------------------------------------------
# Pluggable Provider Interfaces (Future Beeper Replacement Hooks)
# ---------------------------------------------------------------------------

class MessagingProvider(abc.ABC):
    """Abstract messaging backend normalized to Beeper Client API v5 shapes."""

    name: str = "base"

    @abc.abstractmethod
    def get_accounts(self) -> List[Dict[str, Any]]:
        """Returns Beeper v5 account dicts (`accountID`, `network`, `service`, `displayName`, `fullName`)."""

    @abc.abstractmethod
    def list_chats(self, limit: int) -> List[Dict[str, Any]]:
        """Returns `ChatWithPreview` dicts compatible with `SiloBeeperHttp.lean`."""

    @abc.abstractmethod
    def list_messages(self, chat_id: str, limit: int) -> List[Dict[str, Any]]:
        """Returns newest-first `Message` dicts (`id`, `senderName`, `timestamp`, `text`, `isSender`)."""

    @abc.abstractmethod
    def send_message(self, chat_id: str, text: str) -> Dict[str, Any]:
        """Sends a text message into an existing chat."""

    @abc.abstractmethod
    def start_chat(self, account_id: str, recipient: str, message_text: str) -> Dict[str, Any]:
        """Starts a new conversation (optionally sending an initial message)."""

    def mark_read(self, chat_id: str) -> bool:
        return True

    @abc.abstractmethod
    def owns_chat(self, chat_id: str) -> bool:
        """Returns True if `chat_id` belongs to this provider."""

    @abc.abstractmethod
    def owns_account(self, account_id: str) -> bool:
        """Returns True if `account_id` belongs to this provider."""

    def close(self) -> None:
        return None


class CallBridgeProvider(abc.ABC):
    """Interface stub for future direct WhatsApp (`whatsmeow`) & Signal (`libsignal`/`RingRTC`) calls.

    Intended to plug into `drivers/phone/sip_gateway.py` and Silo EL2 RTP audio once
    Wave 7 AoC (`0xA0C00A0C`) speaker/mic capture is live:
      - WhatsApp: Go sidecar (`whatsmeow`) exposing local control socket + PCM/Opus frames.
      - Signal: `libsignal` / RingRTC bridge exposing call signaling + PCM/Opus frames.
    """

    name: str = "call_base"

    @abc.abstractmethod
    def start_call(self, account_id: str, peer: str) -> str:
        """Initiates an outbound voice call and returns a local call ID."""

    @abc.abstractmethod
    def hangup(self, call_id: str) -> bool:
        """Terminates an active call."""

    @abc.abstractmethod
    def on_incoming_call(self, call_id: str, peer: str) -> None:
        """Callback fired when an incoming WhatsApp/Signal call rings."""


# ---------------------------------------------------------------------------
# Provider 1: Beeper Desktop Client API v5 Passthrough (Optional)
# ---------------------------------------------------------------------------

class BeeperV5Provider(MessagingProvider):
    """Proxies Beeper Desktop Local API (`http://127.0.0.1:23373`)."""

    name = "beeper"

    def __init__(self, base_url: str, token: str, timeout_s: float = 10.0) -> None:
        self.base_url = base_url.rstrip("/")
        self.token = token
        self.timeout_s = timeout_s

    def _req(self, method: str, path: str, body: Optional[Dict[str, Any]] = None) -> Any:
        url = f"{self.base_url}{path}"
        data = json.dumps(body, separators=(",", ":")).encode("utf-8") if body is not None else None
        req = urllib.request.Request(url, data=data, method=method)
        if self.token:
            req.add_header("Authorization", f"Bearer {self.token}")
        req.add_header("Accept", "application/json")
        if data is not None:
            req.add_header("Content-Type", "application/json")
        with urllib.request.urlopen(req, timeout=self.timeout_s) as resp:
            raw = resp.read().decode("utf-8", "replace")
            return json.loads(raw) if raw.strip() else {}

    def owns_chat(self, chat_id: str) -> bool:
        return not chat_id.startswith("tw_")

    def owns_account(self, account_id: str) -> bool:
        return account_id != TWILIO_ACCOUNT_ID

    def get_accounts(self) -> List[Dict[str, Any]]:
        try:
            res = self._req("GET", "/v1/accounts")
        except Exception as exc:
            print(f"[HUB] Beeper /v1/accounts unavailable ({_redact_url_error(exc)})", file=sys.stderr, flush=True)
            return []
        if isinstance(res, list):
            return [x for x in res if isinstance(x, dict)]
        if isinstance(res, dict):
            items = res.get("items") or res.get("accounts") or res.get("data") or []
            return [x for x in items if isinstance(x, dict)]
        return []

    def list_chats(self, limit: int) -> List[Dict[str, Any]]:
        lim = max(1, min(50, limit))
        try:
            res = self._req("GET", f"/v1/chats?limit={lim}")
        except Exception as exc:
            print(f"[HUB] Beeper /v1/chats unavailable ({_redact_url_error(exc)})", file=sys.stderr, flush=True)
            return []
        items = res.get("items") if isinstance(res, dict) else (res if isinstance(res, list) else [])
        out: List[Dict[str, Any]] = []
        for chat in items:
            if isinstance(chat, dict):
                out.append(_format_beeper_chat_order(chat))
        return out

    def list_messages(self, chat_id: str, limit: int) -> List[Dict[str, Any]]:
        enc = urllib.parse.quote(chat_id, safe="")
        lim = max(1, min(50, limit))
        res = self._req("GET", f"/v1/chats/{enc}/messages?limit={lim}")
        items = res.get("items") if isinstance(res, dict) else (res if isinstance(res, list) else [])
        return [x for x in items if isinstance(x, dict)]

    def send_message(self, chat_id: str, text: str) -> Dict[str, Any]:
        enc = urllib.parse.quote(chat_id, safe="")
        res = self._req("POST", f"/v1/chats/{enc}/messages", {"text": text})
        return res if isinstance(res, dict) else {"ok": True}

    def start_chat(self, account_id: str, recipient: str, message_text: str) -> Dict[str, Any]:
        payload: Dict[str, Any] = {"accountID": account_id, "allowInvite": True}
        if "@" in recipient:
            payload["user"] = {"email": recipient}
        elif recipient.startswith("+") or recipient.isdigit():
            payload["user"] = {"phoneNumber": recipient}
        else:
            payload["user"] = {"username": recipient}
        if message_text:
            payload["messageText"] = message_text
        res = self._req("POST", "/v1/chats/start", payload)
        return res if isinstance(res, dict) else {"ok": True}

    def mark_read(self, chat_id: str) -> bool:
        enc = urllib.parse.quote(chat_id, safe="")
        try:
            self._req("POST", f"/v1/chats/{enc}/read", {})
            return True
        except Exception:
            return False


# ---------------------------------------------------------------------------
# Provider 2: Twilio SMS (SQLite Inbox + Webhook Ingress + Optional REST Poll)
# ---------------------------------------------------------------------------

@dataclasses.dataclass
class _TwilioMsg:
    sid: str
    peer: str
    timestamp: str
    sort_ts: float
    text: str
    is_sender: bool


class SmsInboxStore:
    """Thread-safe stdlib SQLite inbox (WAL mode, 0600 perms) for restart-safe SMS dedup."""

    def __init__(self, db_path: str) -> None:
        self.db_path = db_path
        self._is_memory = db_path == ":memory:"
        self._lock = threading.Lock()
        if not self._is_memory:
            expanded = os.path.expanduser(db_path)
            self.db_path = expanded
            parent = os.path.dirname(os.path.abspath(expanded))
            os.makedirs(parent, mode=0o700, exist_ok=True)
            fd = os.open(expanded, os.O_CREAT | os.O_RDWR, 0o600)
            try:
                os.fchmod(fd, 0o600)
            finally:
                os.close(fd)
        self._conn = sqlite3.connect(self.db_path, timeout=10.0, check_same_thread=False)
        self._conn.row_factory = sqlite3.Row
        self._init_schema()

    def _enforce_0600(self) -> None:
        if self._is_memory:
            return
        for path in (self.db_path, f"{self.db_path}-wal", f"{self.db_path}-shm"):
            if os.path.exists(path):
                try:
                    mode = os.stat(path).st_mode & 0o777
                    if mode != 0o600:
                        os.chmod(path, 0o600)
                except OSError:
                    pass

    def _init_schema(self) -> None:
        with self._lock:
            if not self._is_memory:
                self._conn.execute("PRAGMA journal_mode=WAL")
                self._conn.execute("PRAGMA synchronous=NORMAL")
                self._conn.execute("PRAGMA busy_timeout=5000")
            self._conn.execute("PRAGMA foreign_keys=ON")
            self._conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS sms_chats (
                    chat_id TEXT PRIMARY KEY,
                    peer TEXT NOT NULL,
                    title TEXT NOT NULL,
                    unread INTEGER NOT NULL DEFAULT 0,
                    updated_at REAL NOT NULL DEFAULT 0
                );
                CREATE TABLE IF NOT EXISTS sms_messages (
                    sid TEXT PRIMARY KEY,
                    chat_id TEXT NOT NULL,
                    peer TEXT NOT NULL,
                    timestamp TEXT NOT NULL,
                    sort_ts REAL NOT NULL,
                    body TEXT NOT NULL,
                    is_sender INTEGER NOT NULL,
                    source TEXT NOT NULL DEFAULT 'unknown',
                    created_at REAL NOT NULL,
                    FOREIGN KEY(chat_id) REFERENCES sms_chats(chat_id)
                );
                CREATE INDEX IF NOT EXISTS idx_sms_messages_chat_sort
                    ON sms_messages(chat_id, sort_ts DESC, sid DESC);
                """
            )
            self._conn.commit()
            self._enforce_0600()

    def journal_mode(self) -> str:
        with self._lock:
            row = self._conn.execute("PRAGMA journal_mode").fetchone()
            return str(row[0]).lower() if row else ""

    def load_chats(self, max_per_chat: int = 100) -> Dict[str, Dict[str, Any]]:
        chats: Dict[str, Dict[str, Any]] = {}
        with self._lock:
            chat_rows = self._conn.execute(
                "SELECT chat_id, peer, title, unread FROM sms_chats"
            ).fetchall()
            for row in chat_rows:
                cid = str(row["chat_id"])
                msg_rows = self._conn.execute(
                    """
                    SELECT sid, peer, timestamp, sort_ts, body, is_sender
                    FROM sms_messages
                    WHERE chat_id = ?
                    ORDER BY sort_ts DESC, sid DESC
                    LIMIT ?
                    """,
                    (cid, max_per_chat),
                ).fetchall()
                msgs = [
                    _TwilioMsg(
                        sid=str(mr["sid"]),
                        peer=str(mr["peer"]),
                        timestamp=str(mr["timestamp"]),
                        sort_ts=float(mr["sort_ts"]),
                        text=str(mr["body"]),
                        is_sender=bool(mr["is_sender"]),
                    )
                    for mr in msg_rows
                ]
                chats[cid] = {
                    "chat_id": cid,
                    "peer": str(row["peer"]),
                    "title": str(row["title"]),
                    "unread": int(row["unread"]),
                    "messages": msgs,
                    "seen_sids": {m.sid for m in msgs},
                }
        return chats

    def insert_message(
        self,
        chat_id: str,
        peer: str,
        title: str,
        sid: str,
        timestamp: str,
        sort_ts: float,
        text: str,
        is_sender: bool,
        count_unread: bool,
        source: str,
    ) -> Tuple[bool, int]:
        """Atomically persists a message idempotently by `sid`; returns `(added, unread_count)`."""
        with self._lock:
            self._conn.execute(
                """
                INSERT OR IGNORE INTO sms_chats (chat_id, peer, title, unread, updated_at)
                VALUES (?, ?, ?, 0, ?)
                """,
                (chat_id, peer, title, sort_ts),
            )
            cur = self._conn.execute(
                """
                INSERT OR IGNORE INTO sms_messages
                    (sid, chat_id, peer, timestamp, sort_ts, body, is_sender, source, created_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (sid, chat_id, peer, timestamp, sort_ts, text, 1 if is_sender else 0, source, time.time()),
            )
            row = self._conn.execute(
                "SELECT peer, unread, updated_at FROM sms_chats WHERE chat_id = ?",
                (chat_id,),
            ).fetchone()
            cur_peer = str(row["peer"]) if row else peer
            cur_unread = int(row["unread"]) if row else 0
            cur_updated = float(row["updated_at"]) if row else 0.0
            if cur.rowcount == 0:
                self._conn.commit()
                self._enforce_0600()
                return False, cur_unread
            if count_unread and not is_sender:
                new_unread = min(99, cur_unread + 1)
            elif is_sender:
                new_unread = 0
            else:
                new_unread = cur_unread
            new_peer = peer if (peer and cur_peer in ("", "unknown")) else cur_peer
            new_title = format_peer_title(new_peer)
            self._conn.execute(
                "UPDATE sms_chats SET peer = ?, title = ?, unread = ?, updated_at = ? WHERE chat_id = ?",
                (new_peer, new_title, new_unread, max(cur_updated, sort_ts), chat_id),
            )
            self._conn.commit()
            self._enforce_0600()
            return True, new_unread

    def set_unread(self, chat_id: str, unread: int) -> bool:
        with self._lock:
            cur = self._conn.execute(
                "UPDATE sms_chats SET unread = ? WHERE chat_id = ?",
                (max(0, min(99, unread)), chat_id),
            )
            self._conn.commit()
            self._enforce_0600()
            return cur.rowcount > 0

    def ensure_chat(self, chat_id: str, peer: str, title: str) -> None:
        with self._lock:
            self._conn.execute(
                "INSERT OR IGNORE INTO sms_chats (chat_id, peer, title, unread, updated_at) VALUES (?, ?, ?, 0, 0)",
                (chat_id, peer, title),
            )
            self._conn.commit()
            self._enforce_0600()

    def close(self) -> None:
        with self._lock:
            self._conn.commit()
            self._conn.close()


@dataclasses.dataclass
class TwilioConfig:
    account_sid: str
    caller_id: str
    auth_token: str = ""
    api_key_sid: str = ""
    api_key_secret: str = ""
    api_base: str = DEFAULT_TWILIO_API_BASE
    poll_sec: float = DEFAULT_TWILIO_POLL_SEC
    webhook_url: str = ""

    @classmethod
    def from_env(
        cls,
        poll_sec: float = DEFAULT_TWILIO_POLL_SEC,
        webhook_url: str = "",
        api_base: str = DEFAULT_TWILIO_API_BASE,
        env_file: Optional[str] = None,
    ) -> Optional["TwilioConfig"]:
        env = _merged_twilio_env(env_file)
        sid = env.get("TWILIO_ACCOUNT_SID", "").strip()
        caller = env.get("TWILIO_CALLER_ID", "").strip()
        auth_tok = env.get("TWILIO_AUTH_TOKEN", "").strip()
        key_sid = env.get("TWILIO_API_KEY_SID", "").strip()
        key_sec = env.get("TWILIO_API_KEY_SECRET", "").strip()
        resolved_wh = (webhook_url or env.get("TWILIO_WEBHOOK_URL", "")).strip()
        if not sid or not (auth_tok or (key_sid and key_sec)):
            return None
        return cls(
            account_sid=sid,
            caller_id=caller,
            auth_token=auth_tok,
            api_key_sid=key_sid,
            api_key_secret=key_sec,
            api_base=api_base.rstrip("/"),
            poll_sec=poll_sec,
            webhook_url=resolved_wh,
        )

    def basic_auth_header(self) -> str:
        if self.api_key_sid and self.api_key_secret:
            user, pwd = self.api_key_sid, self.api_key_secret
        else:
            user, pwd = self.account_sid, self.auth_token
        token = base64.b64encode(f"{user}:{pwd}".encode("utf-8")).decode("ascii")
        return f"Basic {token}"


class TwilioSmsProvider(MessagingProvider):
    """Twilio SMS provider exposing Beeper Client API v5 accounts/chats/messages."""

    name = "twilio_sms"

    def __init__(
        self,
        cfg: Optional[TwilioConfig],
        timeout_s: float = 10.0,
        allow_send: bool = False,
        db_path: str = "",
        webhook_url: str = "",
        webhook_auth_token: str = "",
    ) -> None:
        self.cfg = cfg
        self.timeout_s = timeout_s
        self.allow_send = bool(allow_send)
        self.webhook_url = ((cfg.webhook_url if cfg else "") or webhook_url).strip()
        self.webhook_auth_token = ((cfg.auth_token if cfg else "") or webhook_auth_token).strip()
        self._lock = threading.Lock()
        self._store: Optional[SmsInboxStore] = SmsInboxStore(db_path) if db_path else None
        self._chats: Dict[str, Dict[str, Any]] = self._store.load_chats() if self._store else {}
        self._had_persisted = any(bool(entry["messages"]) for entry in self._chats.values())
        self._stop = threading.Event()
        self._poll_thread: Optional[threading.Thread] = None
        self._seeded = False

    def owns_chat(self, chat_id: str) -> bool:
        return chat_id.startswith("tw_")

    def owns_account(self, account_id: str) -> bool:
        return account_id == TWILIO_ACCOUNT_ID

    def _caller_mask(self) -> str:
        if self.cfg and self.cfg.caller_id:
            return mask_phone(self.cfg.caller_id)
        return "Inbound" if not self.allow_send else "SMS"

    def get_accounts(self) -> List[Dict[str, Any]]:
        if self.cfg is None and not self.webhook_url and not self._chats:
            return []
        return [
            {
                "accountID": TWILIO_ACCOUNT_ID,
                "network": "SMS",
                "service": "SMS",
                "displayName": f"Twilio SMS ({self._caller_mask()})",
                "fullName": "Twilio SMS",
            }
        ]

    def _store_message(
        self,
        sid: str,
        peer: str,
        text: str,
        timestamp: str,
        is_sender: bool,
        count_unread: bool,
        source: str = "unknown",
    ) -> Tuple[str, bool]:
        """Inserts a message idempotently into SQLite + RAM store; returns `(chat_id, added)`."""
        chat_id = normalize_peer_chat_id(peer)
        sort_ts = iso_sort_key(timestamp)
        eff_sid = sid.strip() if sid else ""
        if not eff_sid:
            eff_sid = f"local_{int(time.time() * 1000)}_{secrets.token_hex(4)}"
        title = format_peer_title(peer)
        with self._lock:
            persisted_unread: Optional[int] = None
            if self._store is not None:
                added, persisted_unread = self._store.insert_message(
                    chat_id=chat_id,
                    peer=peer,
                    title=title,
                    sid=eff_sid,
                    timestamp=timestamp,
                    sort_ts=sort_ts,
                    text=text,
                    is_sender=is_sender,
                    count_unread=count_unread,
                    source=source,
                )
                if not added:
                    return chat_id, False
            entry = self._chats.get(chat_id)
            if entry is None:
                entry = {
                    "chat_id": chat_id,
                    "peer": peer,
                    "title": title,
                    "unread": 0,
                    "messages": [],
                    "seen_sids": set(),
                }
                self._chats[chat_id] = entry
            if eff_sid in entry["seen_sids"]:
                return chat_id, False
            entry["seen_sids"].add(eff_sid)
            if peer and (entry["peer"] == "" or entry["peer"] == "unknown"):
                entry["peer"] = peer
                entry["title"] = format_peer_title(peer)
            entry["messages"].append(
                _TwilioMsg(
                    sid=eff_sid,
                    peer=peer,
                    timestamp=timestamp,
                    sort_ts=sort_ts,
                    text=text,
                    is_sender=is_sender,
                )
            )
            # Keep newest-first (matches Beeper Client API v5 and pixel_main.c is_desc = 1)
            entry["messages"].sort(key=lambda m: (m.sort_ts, m.sid), reverse=True)
            if len(entry["messages"]) > 100:
                entry["messages"] = entry["messages"][:100]
            if persisted_unread is not None:
                entry["unread"] = persisted_unread
            elif count_unread and not is_sender:
                entry["unread"] = min(99, entry["unread"] + 1)
            elif is_sender:
                entry["unread"] = 0
        return chat_id, True

    def _twilio_request(
        self,
        method: str,
        path: str,
        form_data: Optional[Dict[str, str]] = None,
    ) -> Dict[str, Any]:
        if self.cfg is None:
            raise RuntimeError("Twilio SMS credentials are not configured")
        url = f"{self.cfg.api_base}{path}"
        data = urllib.parse.urlencode(form_data).encode("utf-8") if form_data is not None else None
        req = urllib.request.Request(url, data=data, method=method)
        req.add_header("Authorization", self.cfg.basic_auth_header())
        req.add_header("Accept", "application/json")
        if data is not None:
            req.add_header("Content-Type", "application/x-www-form-urlencoded")
        with urllib.request.urlopen(req, timeout=self.timeout_s) as resp:
            raw = resp.read().decode("utf-8", "replace")
            return json.loads(raw) if raw.strip() else {}

    def fetch_recent_raw(self, page_size: int = 50) -> List[Dict[str, Any]]:
        if self.cfg is None:
            return []
        lim = max(1, min(100, page_size))
        path = f"/2010-04-01/Accounts/{urllib.parse.quote(self.cfg.account_sid, safe='')}/Messages.json?PageSize={lim}"
        res = self._twilio_request("GET", path)
        msgs = res.get("messages")
        return [m for m in msgs if isinstance(m, dict)] if isinstance(msgs, list) else []

    def poll_now(self) -> int:
        """Polls Twilio Messages REST API and merges new messages; returns added count."""
        if self.cfg is None:
            return 0
        msgs = self.fetch_recent_raw(page_size=50)
        added_total = 0
        first_poll = not self._seeded
        # Oldest first so unread counts and chat state build naturally
        for m in reversed(msgs):
            sid = str(m.get("sid") or "")
            direction = str(m.get("direction") or "").lower()
            is_inbound = direction == "inbound"
            from_num = str(m.get("from") or "")
            to_num = str(m.get("to") or "")
            peer = from_num if is_inbound else to_num
            body = str(m.get("body") or "")
            ts_iso = twilio_ts_to_iso(m.get("date_sent") or m.get("date_created"))
            if not peer:
                continue
            _, added = self._store_message(
                sid=sid,
                peer=peer,
                text=body,
                timestamp=ts_iso,
                is_sender=not is_inbound,
                count_unread=(is_inbound and (not first_poll or self._had_persisted)),
                source="rest",
            )
            if added:
                added_total += 1
        if first_poll and msgs and not self._had_persisted:
            # Mark only the newest inbound message per peer unread on fresh startup if latest
            with self._lock:
                for chat_id, entry in self._chats.items():
                    if entry["messages"] and not entry["messages"][0].is_sender:
                        new_unread = max(1, entry["unread"])
                        entry["unread"] = new_unread
                        if self._store is not None:
                            self._store.set_unread(chat_id, new_unread)
        self._seeded = True
        return added_total

    def start_polling(self) -> None:
        if self.cfg is None or self.cfg.poll_sec <= 0 or self._poll_thread is not None:
            return

        def _loop() -> None:
            while not self._stop.is_set():
                try:
                    added = self.poll_now()
                    if added:
                        print(f"[TWILIO] Polled {added} new SMS message(s)", flush=True)
                except Exception as exc:
                    print(f"[TWILIO] Poll warning ({_redact_url_error(exc)})", file=sys.stderr, flush=True)
                self._stop.wait(self.cfg.poll_sec)

        self._poll_thread = threading.Thread(target=_loop, name="twilio-sms-poller", daemon=True)
        self._poll_thread.start()

    def close(self) -> None:
        self._stop.set()
        if self._poll_thread is not None:
            self._poll_thread.join(timeout=2.0)
            self._poll_thread = None
        if self._store is not None:
            self._store.close()
            self._store = None

    def ingest_webhook_form(self, form_fields: Dict[str, str]) -> str:
        """Ingests a Twilio inbound SMS webhook form payload; returns chat_id."""
        sid = form_fields.get("MessageSid") or form_fields.get("SmsSid") or ""
        sender = form_fields.get("From", "").strip()
        body = form_fields.get("Body", "")
        ts_iso = twilio_ts_to_iso(None)
        chat_id, added = self._store_message(
            sid=sid,
            peer=sender or "unknown",
            text=body,
            timestamp=ts_iso,
            is_sender=False,
            count_unread=True,
            source="webhook",
        )
        if added:
            print(f"[TWILIO] Webhook SMS ingested for {mask_phone(sender)}", flush=True)
        return chat_id

    def list_chats(self, limit: int) -> List[Dict[str, Any]]:
        out: List[Dict[str, Any]] = []
        with self._lock:
            for entry in self._chats.values():
                if not entry["messages"]:
                    continue
                latest = entry["messages"][0]
                preview_text = latest.text.replace("\r", " ").replace("\n", " ")[:120]
                out.append(
                    {
                        "id": entry["chat_id"],
                        "localChatID": entry["chat_id"],
                        "accountID": TWILIO_ACCOUNT_ID,
                        "network": "SMS",
                        "title": entry["title"],
                        "unreadCount": int(entry["unread"]),
                        "lastActivity": latest.timestamp,
                        "preview": {"text": preview_text, "body": preview_text},
                    }
                )
        out.sort(key=lambda c: iso_sort_key(c.get("lastActivity")), reverse=True)
        return out[: max(1, min(50, limit))]

    def list_messages(self, chat_id: str, limit: int) -> List[Dict[str, Any]]:
        lim = max(1, min(50, limit))
        with self._lock:
            entry = self._chats.get(chat_id)
            if entry is None:
                return []
            entry["unread"] = 0
            if self._store is not None:
                self._store.set_unread(chat_id, 0)
            title = entry["title"]
            msgs = entry["messages"][:lim]
        return [
            {
                "id": m.sid,
                "senderName": "You" if m.is_sender else title,
                "timestamp": m.timestamp,
                "text": m.text,
                "isSender": bool(m.is_sender),
            }
            for m in msgs
        ]

    def mark_read(self, chat_id: str) -> bool:
        with self._lock:
            entry = self._chats.get(chat_id)
            if entry is None:
                return False
            entry["unread"] = 0
            if self._store is not None:
                self._store.set_unread(chat_id, 0)
            return True

    def _send_to_peer(self, peer: str, text: str) -> Dict[str, Any]:
        if not self.allow_send:
            raise TwilioOutboundDisabledError(OUTBOUND_DISABLED_MSG)
        if self.cfg is None:
            raise RuntimeError("Twilio SMS credentials are not configured")
        if not self.cfg.caller_id:
            raise RuntimeError("TWILIO_CALLER_ID is required to send outbound SMS")
        if not text:
            raise ValueError("Message text must not be empty")
        path = f"/2010-04-01/Accounts/{urllib.parse.quote(self.cfg.account_sid, safe='')}/Messages.json"
        res = self._twilio_request(
            "POST",
            path,
            {"From": self.cfg.caller_id, "To": peer, "Body": text},
        )
        sid = str(res.get("sid") or f"tw_out_{int(time.time() * 1000)}")
        ts_iso = twilio_ts_to_iso(res.get("date_created") or res.get("date_sent"))
        chat_id, _ = self._store_message(
            sid=sid,
            peer=peer,
            text=text,
            timestamp=ts_iso,
            is_sender=True,
            count_unread=False,
            source="outbound",
        )
        print(f"[TWILIO] Outbound SMS queued for {mask_phone(peer)}", flush=True)
        return {"pendingMessageID": sid, "chatID": chat_id, "id": sid}

    def send_message(self, chat_id: str, text: str) -> Dict[str, Any]:
        if not self.allow_send:
            raise TwilioOutboundDisabledError(OUTBOUND_DISABLED_MSG)
        with self._lock:
            entry = self._chats.get(chat_id)
            peer = entry["peer"] if entry is not None else ""
        if not peer:
            raise KeyError("Unknown Twilio chat")
        return self._send_to_peer(peer, text)

    def start_chat(self, account_id: str, recipient: str, message_text: str) -> Dict[str, Any]:
        del account_id
        if not self.allow_send:
            raise TwilioOutboundDisabledError(OUTBOUND_DISABLED_MSG)
        peer = peer_from_recipient(recipient)
        if message_text:
            return self._send_to_peer(peer, message_text)
        chat_id = normalize_peer_chat_id(peer)
        title = format_peer_title(peer)
        with self._lock:
            if chat_id not in self._chats:
                self._chats[chat_id] = {
                    "chat_id": chat_id,
                    "peer": peer,
                    "title": title,
                    "unread": 0,
                    "messages": [],
                    "seen_sids": set(),
                }
                if self._store is not None:
                    self._store.ensure_chat(chat_id, peer, title)
        return {"chatID": chat_id, "id": chat_id}


# ---------------------------------------------------------------------------
# Unified Hub Router & HTTP Server
# ---------------------------------------------------------------------------

class SiloMsgHub:
    """Aggregates active MessagingProvider instances behind Beeper Client API v5."""

    def __init__(
        self,
        providers: List[MessagingProvider],
        hub_token: str,
        twilio_provider: Optional[TwilioSmsProvider] = None,
    ) -> None:
        self.providers = providers
        self.hub_token = hub_token
        self.twilio_provider = twilio_provider
        self.call_providers: List[CallBridgeProvider] = []
        self._ev_cond = threading.Condition()
        self._ev_seq = 0
        self._ev_last: Dict[str, Any] = {
            "seq": 0,
            "unread": 0,
            "chatID": "",
            "title": "",
            "preview": "",
        }
        self._ev_sig: Optional[Tuple[str, str, int, str]] = None
        self._watch_stop = threading.Event()
        self._watch_thread: Optional[threading.Thread] = None

    def notify_change(self, chat_id: str, title: str, preview: str, unread: int) -> int:
        clean_title = (title or "New Message").replace("\r", " ").replace("\n", " ")[:48]
        clean_prev = (preview or "").replace("\r", " ").replace("\n", " ")[:96]
        with self._ev_cond:
            self._ev_seq += 1
            seq = self._ev_seq
            self._ev_last = {
                "seq": seq,
                "unread": max(0, int(unread)),
                "chatID": str(chat_id or "")[:64],
                "title": clean_title,
                "preview": clean_prev,
            }
            self._ev_cond.notify_all()
            return seq

    def current_event_seq(self) -> int:
        with self._ev_cond:
            return self._ev_seq

    def wait_for_event(self, since_seq: int, timeout_s: float = 20.0) -> Dict[str, Any]:
        dur = max(0.5, min(25.0, float(timeout_s)))
        deadline = time.monotonic() + dur
        with self._ev_cond:
            while self._ev_seq <= since_seq and not self._watch_stop.is_set():
                rem = deadline - time.monotonic()
                if rem <= 0:
                    break
                self._ev_cond.wait(timeout=rem)
            changed = self._ev_seq > since_seq
            ev = dict(self._ev_last)
            ev["changed"] = changed
            if not changed:
                ev["seq"] = self._ev_seq
            return ev

    def start_event_watcher(self, interval_s: float = 3.0) -> None:
        if interval_s <= 0 or self._watch_thread is not None:
            return
        try:
            init_chats = self.list_chats(1).get("items") or []
            if init_chats:
                c0 = init_chats[0]
                prev0 = (c0.get("preview") or {}).get("text") or ""
                self._ev_sig = (
                    str(c0.get("id") or ""),
                    str(c0.get("lastActivity") or ""),
                    int(c0.get("unreadCount") or 0),
                    str(prev0),
                )
        except Exception:
            pass

        def _watch_loop() -> None:
            while not self._watch_stop.wait(interval_s):
                try:
                    items = self.list_chats(1).get("items") or []
                    if not items:
                        continue
                    c0 = items[0]
                    prev0 = (c0.get("preview") or {}).get("text") or ""
                    sig = (
                        str(c0.get("id") or ""),
                        str(c0.get("lastActivity") or ""),
                        int(c0.get("unreadCount") or 0),
                        str(prev0),
                    )
                    if self._ev_sig is None:
                        self._ev_sig = sig
                    elif sig != self._ev_sig:
                        self._ev_sig = sig
                        total_u = sum(int(x.get("unreadCount") or 0) for x in items)
                        self.notify_change(sig[0], str(c0.get("title") or "Beeper"), sig[3], max(1, total_u))
                except Exception:
                    pass

        self._watch_thread = threading.Thread(target=_watch_loop, name="hub-event-watcher", daemon=True)
        self._watch_thread.start()

    def check_auth(self, auth_header: str) -> bool:
        if not self.hub_token:
            return False
        if not auth_header.startswith("Bearer "):
            return False
        presented = auth_header[7:].strip()
        if not presented:
            return False
        return hmac.compare_digest(presented, self.hub_token)

    def get_accounts(self) -> Dict[str, Any]:
        merged: List[Dict[str, Any]] = []
        for p in self.providers:
            merged.extend(p.get_accounts())
        return {"items": merged}

    def list_chats(self, limit: int) -> Dict[str, Any]:
        lim = max(1, min(50, limit))
        merged: List[Dict[str, Any]] = []
        for p in self.providers:
            merged.extend(p.list_chats(lim))
        merged.sort(key=lambda c: iso_sort_key(c.get("lastActivity")), reverse=True)
        has_more = len(merged) > lim
        return {"items": merged[:lim], "hasMore": has_more}

    def _provider_for_chat(self, chat_id: str) -> Optional[MessagingProvider]:
        for p in self.providers:
            if p.owns_chat(chat_id):
                return p
        return None

    def _provider_for_account(self, account_id: str) -> Optional[MessagingProvider]:
        for p in self.providers:
            if p.owns_account(account_id):
                return p
        return None

    def list_messages(self, chat_id: str, limit: int) -> Dict[str, Any]:
        p = self._provider_for_chat(chat_id)
        if p is None:
            raise KeyError("No provider for chat")
        return {"items": p.list_messages(chat_id, max(1, min(50, limit)))}

    def send_message(self, chat_id: str, text: str) -> Dict[str, Any]:
        p = self._provider_for_chat(chat_id)
        if p is None:
            raise KeyError("No provider for chat")
        return p.send_message(chat_id, text)

    def start_chat(self, account_id: str, recipient: str, message_text: str) -> Dict[str, Any]:
        p = self._provider_for_account(account_id)
        if p is None:
            raise KeyError("No provider for account")
        return p.start_chat(account_id, recipient, message_text)

    def mark_read(self, chat_id: str) -> bool:
        p = self._provider_for_chat(chat_id)
        return p.mark_read(chat_id) if p is not None else False

    def close(self) -> None:
        self._watch_stop.set()
        with self._ev_cond:
            self._ev_cond.notify_all()
        if self._watch_thread is not None:
            self._watch_thread.join(timeout=1.5)
            self._watch_thread = None
        for p in self.providers:
            p.close()


def _spec_payload() -> Dict[str, Any]:
    return {
        "info": {
            "title": "Silo Messaging Hub (Beeper Client API)",
            "version": "5.0.0",
        },
        "paths": {
            "/v1/accounts": {},
            "/v1/chats": {},
            "/v1/chats/{chatID}/messages": {},
            "/v1/chats/{chatID}/read": {},
            "/v1/chats/start": {},
        },
    }


def _is_backup_data_plane_path(method: str, path: str) -> bool:
    """Strictly allowlists only the device-signed silo-backup data-plane paths.
    Admin control plane (/admin/v1/*) is NEVER exposed through the public tunnel."""
    if method == "GET" and path == "/v1/account":
        return True
    if method == "POST" and path == "/v1/query":
        return True
    if method in ("GET", "PUT", "DELETE") and path.startswith("/v1/records/"):
        return True
    return False


DEFAULT_BACKUP_UPSTREAM = os.environ.get("SILO_BACKUP_UPSTREAM", "http://127.0.0.1:8787")


def make_hub_server(
    bind: str,
    port: int,
    hub: SiloMsgHub,
    backup_upstream: str = DEFAULT_BACKUP_UPSTREAM,
) -> http.server.ThreadingHTTPServer:
    backup_parsed = urllib.parse.urlparse(backup_upstream) if backup_upstream else None

    class _Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: Any) -> None:
            del fmt, args  # Suppress default request logging to avoid leaking chat IDs/tokens.

        def _proxy_backup_request(self, method: str) -> None:
            if not backup_upstream or backup_parsed is None or not backup_parsed.hostname:
                self._send_json(503, {"ok": False, "error": "backup_disabled"})
                return
            try:
                body = self._read_body(max_bytes=33_554_432) if method in ("POST", "PUT") else b""
            except ValueError:
                self._send_json(413, {"ok": False, "error": "recordTooLarge"})
                return
            fwd_headers: Dict[str, str] = {}
            for hk in (
                "Content-Type",
                "Accept",
                "If-Match",
                "X-Silo-Device",
                "X-Silo-Timestamp",
                "X-Silo-Signature",
                "X-Silo-Body-Sha256",
                "X-Silo-Fields",
            ):
                hv = self.headers.get(hk)
                if hv is not None:
                    fwd_headers[hk] = hv
            if method in ("POST", "PUT"):
                fwd_headers["Content-Length"] = str(len(body))
            conn_cls = http.client.HTTPSConnection if backup_parsed.scheme == "https" else http.client.HTTPConnection
            up_port = backup_parsed.port or (443 if backup_parsed.scheme == "https" else 80)
            conn = conn_cls(backup_parsed.hostname, up_port, timeout=25)
            try:
                conn.request(method, self.path, body=body if method in ("POST", "PUT") else None, headers=fwd_headers)
                resp = conn.getresponse()
                resp_body = resp.read()
                self.send_response(resp.status)
                for rk in (
                    "Content-Type",
                    "Cache-Control",
                    "ETag",
                    "Date",
                    "X-Silo-Fields",
                    "X-Silo-Saved-At",
                    "X-Silo-Size-Bytes",
                ):
                    rv = resp.getheader(rk)
                    if rv is not None:
                        self.send_header(rk, rv)
                self.send_header("Content-Length", str(len(resp_body)))
                self.send_header("Connection", "close")
                self.end_headers()
                if resp_body:
                    self.wfile.write(resp_body)
            except OSError:
                self._send_json(503, {"ok": False, "error": "backup_offline"})
            finally:
                conn.close()

        def _send_json(self, code: int, obj: Dict[str, Any]) -> None:
            raw = json.dumps(obj, separators=(",", ":")).encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("X-Beeper-Desktop-Version", "silo-msg-hub/1.0")
            self.end_headers()
            self.wfile.write(raw)

        def _send_sse_event(self, ev: Dict[str, Any]) -> None:
            raw = (
                f"id: {ev.get('seq', 0)}\n"
                f"event: msg\n"
                f"data: {json.dumps(ev, separators=(',', ':'), ensure_ascii=False)}\n\n"
            ).encode("utf-8")
            self.wfile.write(raw)
            self.wfile.flush()

        def _send_xml(self, code: int, xml_text: str) -> None:
            raw = xml_text.encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", "text/xml; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

        def _read_body(self, max_bytes: int = 65536) -> bytes:
            length = int(self.headers.get("Content-Length") or "0")
            if length < 0 or length > max_bytes:
                raise ValueError("Invalid Content-Length")
            return self.rfile.read(length) if length > 0 else b""

        def _require_auth(self) -> bool:
            if not hub.check_auth(self.headers.get("Authorization", "")):
                self._send_json(401, {"error": "unauthorized"})
                return False
            return True

        def do_GET(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            path = parsed.path
            qs = urllib.parse.parse_qs(parsed.query)
            if _is_backup_data_plane_path("GET", path):
                self._proxy_backup_request("GET")
                return
            if path == "/health":
                info: Dict[str, Any] = {"ok": True, "providers": [p.name for p in hub.providers]}
                if hub.twilio_provider is not None:
                    info["twilio_outbound_enabled"] = bool(hub.twilio_provider.allow_send)
                self._send_json(200, info)
                return
            if path == "/v1/spec":
                self._send_json(200, _spec_payload())
                return
            if not path.startswith("/v1/"):
                self._send_json(404, {"error": "not_found"})
                return
            if not self._require_auth():
                return
            if path == "/v1/events/wait":
                try:
                    since_seq = int((qs.get("since") or ["0"])[0])
                except ValueError:
                    since_seq = 0
                try:
                    wait_sec = float((qs.get("timeout") or ["20"])[0])
                except ValueError:
                    wait_sec = 20.0
                ev = hub.wait_for_event(since_seq, timeout_s=wait_sec)
                self._send_json(200, ev)
                return
            if path == "/v1/events/stream":
                try:
                    since_seq = int((qs.get("since") or ["0"])[0])
                except ValueError:
                    since_seq = 0
                self.send_response(200)
                self.send_header("Content-Type", "text/event-stream; charset=utf-8")
                self.send_header("Cache-Control", "no-cache")
                self.send_header("Connection", "close")
                self.end_headers()
                cur_seq = since_seq
                for _ in range(3):
                    ev = hub.wait_for_event(cur_seq, timeout_s=1.0 if qs.get("once") else 15.0)
                    if ev.get("changed"):
                        cur_seq = int(ev["seq"])
                        self._send_sse_event(ev)
                    else:
                        self.wfile.write(b": keepalive\n\n")
                        self.wfile.flush()
                    if qs.get("once"):
                        break
                return
            if path == "/v1/accounts":
                self._send_json(200, hub.get_accounts())
                return
            if path == "/v1/chats":
                try:
                    lim = int((qs.get("limit") or ["6"])[0])
                except ValueError:
                    lim = 6
                self._send_json(200, hub.list_chats(lim))
                return
            if path.startswith("/v1/chats/") and path.endswith("/messages"):
                raw_cid = path[len("/v1/chats/") : -len("/messages")]
                chat_id = urllib.parse.unquote(raw_cid)
                try:
                    lim = int((qs.get("limit") or ["20"])[0])
                except ValueError:
                    lim = 20
                try:
                    self._send_json(200, hub.list_messages(chat_id, lim))
                except KeyError:
                    self._send_json(404, {"error": "chat_not_found"})
                except Exception as exc:
                    self._send_json(502, {"error": _redact_url_error(exc)})
                return
            self._send_json(404, {"error": "not_found"})

        def do_POST(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            path = parsed.path
            if _is_backup_data_plane_path("POST", path):
                self._proxy_backup_request("POST")
                return
            if path == "/twilio/sms":
                tw = hub.twilio_provider
                if tw is None:
                    self._send_json(404, {"error": "twilio_disabled"})
                    return
                try:
                    raw = self._read_body(max_bytes=32768)
                except ValueError:
                    self._send_json(400, {"error": "bad_content_length"})
                    return
                form = _parse_single_form(raw)
                if tw.webhook_url and tw.webhook_auth_token:
                    sig = self.headers.get("X-Twilio-Signature", "")
                    if not validate_twilio_signature(tw.webhook_url, form, sig, tw.webhook_auth_token):
                        print("[TWILIO] Rejected webhook with invalid signature", file=sys.stderr, flush=True)
                        self._send_json(403, {"error": "invalid_signature"})
                        return
                chat_id = tw.ingest_webhook_form(form)
                c_list = [c for c in tw.list_chats(20) if c.get("id") == chat_id]
                if c_list:
                    c0 = c_list[0]
                    hub.notify_change(
                        chat_id,
                        str(c0.get("title") or "SMS"),
                        str((c0.get("preview") or {}).get("text") or form.get("Body") or ""),
                        int(c0.get("unreadCount") or 1),
                    )
                else:
                    hub.notify_change(chat_id, mask_phone(form.get("From", "")), form.get("Body", ""), 1)
                self._send_xml(200, TWIML_EMPTY)
                return

            if not path.startswith("/v1/"):
                self._send_json(404, {"error": "not_found"})
                return
            if not self._require_auth():
                return
            try:
                raw = self._read_body(max_bytes=65536)
                body = json.loads(raw.decode("utf-8", "replace")) if raw.strip() else {}
                if not isinstance(body, dict):
                    raise ValueError("JSON body must be an object")
            except Exception:
                self._send_json(400, {"error": "invalid_json"})
                return

            if path == "/v1/chats/start":
                acct_id = str(body.get("accountID") or "").strip()
                recip, msg_text = _extract_start_recipient(body)
                if not acct_id or not recip:
                    self._send_json(400, {"error": "missing_account_or_recipient"})
                    return
                try:
                    self._send_json(200, hub.start_chat(acct_id, recip, msg_text))
                except PermissionError as exc:
                    if isinstance(exc, TwilioOutboundDisabledError):
                        print("[TWILIO] Blocked outbound SMS (HTTP 403, inbound-only mode)", file=sys.stderr, flush=True)
                    self._send_json(403, {"error": str(exc)})
                except ValueError as exc:
                    self._send_json(400, {"error": str(exc)})
                except KeyError:
                    self._send_json(404, {"error": "account_not_found"})
                except Exception as exc:
                    self._send_json(502, {"error": _redact_url_error(exc)})
                return

            if path.startswith("/v1/chats/") and path.endswith("/messages"):
                raw_cid = path[len("/v1/chats/") : -len("/messages")]
                chat_id = urllib.parse.unquote(raw_cid)
                text = str(body.get("text") or "")
                if not text:
                    self._send_json(400, {"error": "empty_text"})
                    return
                try:
                    self._send_json(200, hub.send_message(chat_id, text))
                except PermissionError as exc:
                    if isinstance(exc, TwilioOutboundDisabledError):
                        print("[TWILIO] Blocked outbound SMS (HTTP 403, inbound-only mode)", file=sys.stderr, flush=True)
                    self._send_json(403, {"error": str(exc)})
                except KeyError:
                    self._send_json(404, {"error": "chat_not_found"})
                except Exception as exc:
                    self._send_json(502, {"error": _redact_url_error(exc)})
                return

            if path.startswith("/v1/chats/") and path.endswith("/read"):
                raw_cid = path[len("/v1/chats/") : -len("/read")]
                chat_id = urllib.parse.unquote(raw_cid)
                self._send_json(200, {"ok": hub.mark_read(chat_id)})
                return

            self._send_json(404, {"error": "not_found"})

        def do_PUT(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            if _is_backup_data_plane_path("PUT", parsed.path):
                self._proxy_backup_request("PUT")
                return
            self._send_json(404, {"error": "not_found"})

        def do_DELETE(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            if _is_backup_data_plane_path("DELETE", parsed.path):
                self._proxy_backup_request("DELETE")
                return
            self._send_json(404, {"error": "not_found"})

    class _ReuseServer(http.server.ThreadingHTTPServer):
        allow_reuse_address = True
        daemon_threads = True

    return _ReuseServer((bind, port), _Handler)


# ---------------------------------------------------------------------------
# One-Shot Privacy-Safe Twilio Diagnostic (`--check-twilio`)
# ---------------------------------------------------------------------------

def cmd_check_twilio(env_file: Optional[str] = DEFAULT_TWILIO_ENV_FILE) -> int:
    cfg = TwilioConfig.from_env(poll_sec=0.0, env_file=env_file)
    if cfg is None:
        print(
            "ERROR: Missing Twilio REST credentials in env.\n"
            "Set TWILIO_ACCOUNT_SID and either (TWILIO_API_KEY_SID + TWILIO_API_KEY_SECRET) "
            "or TWILIO_AUTH_TOKEN (e.g. inside ~/.silo_twilio.env).",
            file=sys.stderr,
        )
        return 2
    prov = TwilioSmsProvider(cfg)
    try:
        msgs = prov.fetch_recent_raw(page_size=10)
    except Exception as exc:
        print(f"ERROR: Twilio Messages API fetch failed ({_redact_url_error(exc)}).", file=sys.stderr)
        return 1
    if not msgs:
        print(f"[CHECK] Caller {mask_phone(cfg.caller_id)}: 0 messages found in Twilio REST API.")
        return 0
    print(f"[CHECK] Caller {mask_phone(cfg.caller_id)}: showing latest {len(msgs)} message(s) (bodies redacted):")
    for m in msgs:
        direction = str(m.get("direction") or "?")
        status = str(m.get("status") or "?")
        err_code = m.get("error_code")
        ts = twilio_ts_to_iso(m.get("date_sent") or m.get("date_created"))
        frm = mask_phone(str(m.get("from") or ""))
        to = mask_phone(str(m.get("to") or ""))
        err_sfx = f" error_code={err_code}" if err_code not in (None, "", 0) else ""
        print(f"  {ts}  {direction:12s}  {status:10s}  {frm} -> {to}{err_sfx}")
    return 0


# ---------------------------------------------------------------------------
# Offline Self-Test Suite (`--self-test`)
# ---------------------------------------------------------------------------

def _run_self_test() -> int:
    import unittest

    this_dir = os.path.dirname(os.path.abspath(__file__))
    if this_dir not in sys.path:
        sys.path.insert(0, this_dir)
    try:
        import beeper_usb_proxy  # type: ignore[import-not-found]
    except ImportError:
        beeper_usb_proxy = None  # standalone repo mode

    class TestSiloMsgHub(unittest.TestCase):
        def _start_mock_beeper(self, token: str):
            sent: List[Tuple[str, Dict[str, Any]]] = []

            class _BeeperHandler(http.server.BaseHTTPRequestHandler):
                def log_message(self, fmt: str, *args: Any) -> None:
                    del fmt, args

                def _reply(self, code: int, obj: Any) -> None:
                    raw = json.dumps(obj).encode("utf-8")
                    self.send_response(code)
                    self.send_header("Content-Type", "application/json")
                    self.send_header("Content-Length", str(len(raw)))
                    self.end_headers()
                    self.wfile.write(raw)

                def _ok_auth(self) -> bool:
                    return self.headers.get("Authorization") == f"Bearer {token}"

                def do_GET(self) -> None:
                    if not self._ok_auth():
                        self._reply(401, {"error": "unauthorized"})
                        return
                    if self.path == "/v1/accounts":
                        self._reply(
                            200,
                            {
                                "items": [
                                    {
                                        "accountID": "wa_acc",
                                        "network": "WhatsApp",
                                        "service": "whatsapp",
                                        "displayName": "WA Test",
                                        "fullName": "WA Test",
                                    }
                                ]
                            },
                        )
                    elif self.path.startswith("/v1/chats?"):
                        self._reply(
                            200,
                            {
                                "items": [
                                    {
                                        "id": "!wa1:beeper.local",
                                        "localChatID": "wa1",
                                        "accountID": "wa_acc",
                                        "network": "WhatsApp",
                                        "title": "Alice WA",
                                        "unreadCount": 2,
                                        "lastActivity": "2026-12-15T17:20:00Z",
                                        "preview": {"text": "hey from wa", "body": "hey from wa"},
                                    }
                                ],
                                "hasMore": False,
                            },
                        )
                    elif self.path.startswith("/v1/chats/wa1/messages"):
                        self._reply(
                            200,
                            {
                                "items": [
                                    {
                                        "id": "m_wa_1",
                                        "senderName": "Alice WA",
                                        "timestamp": "2026-12-15T17:20:00Z",
                                        "text": "hey from wa",
                                        "isSender": False,
                                    }
                                ]
                            },
                        )
                    else:
                        self._reply(404, {"error": "not_found"})

                def do_POST(self) -> None:
                    if not self._ok_auth():
                        self._reply(401, {"error": "unauthorized"})
                        return
                    ln = int(self.headers.get("Content-Length") or "0")
                    body = json.loads(self.rfile.read(ln).decode("utf-8")) if ln else {}
                    sent.append((self.path, body))
                    self._reply(200, {"pendingMessageID": "wa_p1", "ok": True})

            srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), _BeeperHandler)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            return srv, f"http://127.0.0.1:{srv.server_address[1]}", sent

        def _start_mock_twilio(self):
            posted: List[Dict[str, str]] = []

            class _TwHandler(http.server.BaseHTTPRequestHandler):
                def log_message(self, fmt: str, *args: Any) -> None:
                    del fmt, args

                def _reply(self, code: int, obj: Any) -> None:
                    raw = json.dumps(obj).encode("utf-8")
                    self.send_response(code)
                    self.send_header("Content-Type", "application/json")
                    self.send_header("Content-Length", str(len(raw)))
                    self.end_headers()
                    self.wfile.write(raw)

                def do_GET(self) -> None:
                    if "/Messages.json" not in self.path:
                        self._reply(404, {"error": "not_found"})
                        return
                    self._reply(
                        200,
                        {
                            "messages": [
                                {
                                    "sid": "SM_IN_2",
                                    "direction": "inbound",
                                    "from": "22395",
                                    "to": "+15550003680",
                                    "body": "Code 424242",
                                    "date_sent": "Tue, 15 Dec 2026 17:22:00 +0000",
                                    "status": "received",
                                },
                                {
                                    "sid": "SM_IN_1",
                                    "direction": "inbound",
                                    "from": "+15551112222",
                                    "to": "+15550003680",
                                    "body": "Older sms",
                                    "date_sent": "Tue, 15 Dec 2026 17:10:00 +0000",
                                    "status": "received",
                                },
                                {
                                    "sid": "SM_ALNUM",
                                    "direction": "inbound",
                                    "from": "AUTH-SVC!",
                                    "to": "+15550003680",
                                    "body": "Alnum code",
                                    "date_sent": "Tue, 15 Dec 2026 17:05:00 +0000",
                                    "status": "received",
                                },
                            ]
                        },
                    )

                def do_POST(self) -> None:
                    ln = int(self.headers.get("Content-Length") or "0")
                    form = _parse_single_form(self.rfile.read(ln) if ln else b"")
                    posted.append(form)
                    self._reply(
                        201,
                        {
                            "sid": f"SM_OUT_{len(posted)}",
                            "date_created": "Tue, 15 Dec 2026 17:30:00 +0000",
                            "status": "queued",
                        },
                    )

            srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), _TwHandler)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            return srv, f"http://127.0.0.1:{srv.server_address[1]}", posted

        def _http_json(self, method: str, url: str, token: str = "", body: Any = None):
            data = json.dumps(body).encode("utf-8") if body is not None else None
            req = urllib.request.Request(url, data=data, method=method)
            if token:
                req.add_header("Authorization", f"Bearer {token}")
            if data is not None:
                req.add_header("Content-Type", "application/json")
            try:
                with urllib.request.urlopen(req, timeout=5) as r:
                    return r.status, json.loads(r.read().decode("utf-8"))
            except urllib.error.HTTPError as exc:
                return exc.code, json.loads(exc.read().decode("utf-8"))

        def test_signature_validation(self) -> None:
            url = "https://example.test/twilio/sms"
            params = {"Body": "Your code is 123456", "From": "+15551112222", "MessageSid": "SM123"}
            secret = "unit_test_auth_token"
            payload = url + "".join(f"{k}{params[k]}" for k in sorted(params))
            good_sig = base64.b64encode(hmac.new(secret.encode(), payload.encode(), hashlib.sha1).digest()).decode()
            self.assertTrue(validate_twilio_signature(url, params, good_sig, secret))
            bad_params = dict(params, Body="tampered")
            self.assertFalse(validate_twilio_signature(url, bad_params, good_sig, secret))
            self.assertFalse(validate_twilio_signature(url, params, "", secret))

        def test_twilio_poll_and_ids(self) -> None:
            self.assertEqual(twilio_ts_to_iso("Tue, 15 Dec 2026 17:22:00 +0000"), "2026-12-15T17:22:00Z")
            self.assertLessEqual(len(normalize_peer_chat_id("+" + "9" * 80)), MAX_CHAT_ID_LEN)
            self.assertTrue(normalize_peer_chat_id("AUTH-SVC!").startswith("tw_s_"))
            self.assertEqual(mask_phone("+15551113680"), "***3680")

            tw_srv, tw_url, _ = self._start_mock_twilio()
            try:
                cfg = TwilioConfig(
                    account_sid="AC_UNIT_TEST",
                    caller_id="+15550003680",
                    auth_token="tok_unit",
                    api_base=tw_url,
                    poll_sec=0.0,
                )
                tw = TwilioSmsProvider(cfg)
                self.assertEqual(tw.poll_now(), 3)
                # Idempotent re-poll
                self.assertEqual(tw.poll_now(), 0)
                chats = tw.list_chats(6)
                self.assertEqual(len(chats), 3)
                self.assertEqual(chats[0]["id"], "tw_22395")
                self.assertEqual(chats[0]["network"], "SMS")
                self.assertEqual(chats[0]["preview"]["text"], "Code 424242")
                self.assertLessEqual(len(chats[0]["id"]), MAX_CHAT_ID_LEN)
            finally:
                tw_srv.shutdown()
                tw_srv.server_close()

        def test_unified_hub_webhook_auth_routing_and_proxy_compat(self) -> None:
            tok = "hub_test_token_123"
            webhook_url = "https://hub.example.test/twilio/sms"
            tw_auth = "tw_webhook_secret"
            bp_srv, bp_url, bp_sent = self._start_mock_beeper(tok)
            tw_srv, tw_url, tw_posted = self._start_mock_twilio()
            bp = BeeperV5Provider(bp_url, tok)
            tw = TwilioSmsProvider(
                TwilioConfig(
                    account_sid="AC_UNIT_TEST",
                    caller_id="+15550003680",
                    auth_token=tw_auth,
                    api_base=tw_url,
                    poll_sec=0.0,
                    webhook_url=webhook_url,
                ),
                allow_send=True,
            )
            tw.poll_now()
            hub = SiloMsgHub([bp, tw], hub_token=tok, twilio_provider=tw)
            srv = make_hub_server("127.0.0.1", 0, hub)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            hub_url = f"http://127.0.0.1:{srv.server_address[1]}"
            try:
                # 1. Auth enforcement
                st_no, _ = self._http_json("GET", f"{hub_url}/v1/chats?limit=6")
                self.assertEqual(st_no, 401)
                st_bad, _ = self._http_json("GET", f"{hub_url}/v1/chats?limit=6", token="wrong")
                self.assertEqual(st_bad, 401)

                # 2. Webhook rejects bad sig, accepts valid sig and returns <Response/>
                form = {"MessageSid": "SM_WH_1", "From": "+15559998888", "To": "+15550003680", "Body": "OTP 987654"}
                body_bytes = urllib.parse.urlencode(form).encode("utf-8")
                bad_req = urllib.request.Request(
                    f"{hub_url}/twilio/sms",
                    data=body_bytes,
                    method="POST",
                    headers={"Content-Type": "application/x-www-form-urlencoded", "X-Twilio-Signature": "bad"},
                )
                with self.assertRaises(urllib.error.HTTPError) as ctx:
                    urllib.request.urlopen(bad_req, timeout=5)
                self.assertEqual(ctx.exception.code, 403)

                sig_payload = webhook_url + "".join(f"{k}{form[k]}" for k in sorted(form))
                good_sig = base64.b64encode(hmac.new(tw_auth.encode(), sig_payload.encode(), hashlib.sha1).digest()).decode()
                ok_req = urllib.request.Request(
                    f"{hub_url}/twilio/sms",
                    data=body_bytes,
                    method="POST",
                    headers={"Content-Type": "application/x-www-form-urlencoded", "X-Twilio-Signature": good_sig},
                )
                with urllib.request.urlopen(ok_req, timeout=5) as r:
                    self.assertEqual(r.status, 200)
                    xml = r.read().decode("utf-8")
                    self.assertIn("<Response/>", xml)

                # 3. Merged /v1/accounts and /v1/chats?limit=6 sorted newest-first + exact key order
                st_acc, acc = self._http_json("GET", f"{hub_url}/v1/accounts", token=tok)
                self.assertEqual(st_acc, 200)
                self.assertEqual({a["accountID"] for a in acc["items"]}, {"wa_acc", TWILIO_ACCOUNT_ID})

                st_ch, ch = self._http_json("GET", f"{hub_url}/v1/chats?limit=6", token=tok)
                self.assertEqual(st_ch, 200)
                self.assertGreaterEqual(len(ch["items"]), 4)
                top = ch["items"][0]
                self.assertEqual(top["id"], "tw_15559998888")
                self.assertEqual(list(top.keys())[0], "id")
                self.assertEqual(list(top.keys())[-1], "preview")
                self.assertEqual(top["network"], "SMS")
                self.assertEqual(top["preview"]["text"], "OTP 987654")
                self.assertEqual(top["unreadCount"], 1)
                self.assertIn("!wa1:beeper.local", [x["id"] for x in ch["items"]])

                # 4. /v1/chats/{id}/messages returns newest-first and clears unread
                st_m, msgs = self._http_json("GET", f"{hub_url}/v1/chats/tw_15559998888/messages", token=tok)
                self.assertEqual(st_m, 200)
                self.assertEqual(msgs["items"][0]["text"], "OTP 987654")
                self.assertIs(msgs["items"][0]["isSender"], False)

                # 5. Outbound routing: Twilio vs Beeper
                st_tw_s, tw_s = self._http_json(
                    "POST", f"{hub_url}/v1/chats/tw_15559998888/messages", token=tok, body={"text": "Got it"}
                )
                self.assertEqual(st_tw_s, 200)
                self.assertEqual(tw_s["pendingMessageID"], "SM_OUT_1")
                self.assertEqual(tw_posted[-1]["To"], "+15559998888")

                st_tw_new, tw_new = self._http_json(
                    "POST",
                    f"{hub_url}/v1/chats/start",
                    token=tok,
                    body={"accountID": TWILIO_ACCOUNT_ID, "user": {"phoneNumber": "(555) 222-3333"}, "allowInvite": True, "messageText": "Hi"},
                )
                self.assertEqual(st_tw_new, 200)
                self.assertEqual(tw_new["chatID"], "tw_15552223333")
                self.assertEqual(tw_posted[-1]["To"], "+15552223333")

                st_bp_s, _ = self._http_json(
                    "POST", f"{hub_url}/v1/chats/wa1/messages", token=tok, body={"text": "Hello WA"}
                )
                self.assertEqual(st_bp_s, 200)
                self.assertEqual(bp_sent[-1][0], "/v1/chats/wa1/messages")

                # 6. Optional beeper_usb_proxy.py probe & parse compatibility
                if beeper_usb_proxy is not None:
                    probe = beeper_usb_proxy.probe_beeper_local_api(hub_url, tok)
                    self.assertTrue(probe["reachable"])
                    self.assertTrue(probe["auth_ok"])
                    self.assertEqual(probe["chats_endpoint"], "/v1/chats")
                    parsed_threads = beeper_usb_proxy.BeeperDesktopLocalBackend.parse_chats_response(ch)
                    self.assertEqual(parsed_threads[0].network, beeper_usb_proxy.NET_SMS)
                    self.assertEqual(parsed_threads[0].room_id, "tw_15559998888")

                # 7. WAN /v1/events/wait wakes immediately on incoming webhook
                cur_seq = hub.current_event_seq()
                wait_out: Dict[str, Any] = {}
                def _wait_worker() -> None:
                    st_w, ev_w = self._http_json("GET", f"{hub_url}/v1/events/wait?since={cur_seq}&timeout=10", token=tok)
                    wait_out["status"] = st_w
                    wait_out["body"] = ev_w
                wt = threading.Thread(target=_wait_worker, daemon=True)
                wt.start()
                time.sleep(0.05)
                form2 = {"MessageSid": "SM_WH_PUSH", "From": "+15559998888", "To": "+15550003680", "Body": "Push test hello"}
                body2 = urllib.parse.urlencode(form2).encode("utf-8")
                sig2_pay = webhook_url + "".join(f"{k}{form2[k]}" for k in sorted(form2))
                sig2 = base64.b64encode(hmac.new(tw_auth.encode(), sig2_pay.encode(), hashlib.sha1).digest()).decode()
                req2 = urllib.request.Request(
                    f"{hub_url}/twilio/sms",
                    data=body2,
                    method="POST",
                    headers={"Content-Type": "application/x-www-form-urlencoded", "X-Twilio-Signature": sig2},
                )
                with urllib.request.urlopen(req2, timeout=5) as r2:
                    self.assertEqual(r2.status, 200)
                wt.join(timeout=3.0)
                self.assertEqual(wait_out.get("status"), 200)
                self.assertTrue(wait_out["body"]["changed"])
                self.assertEqual(wait_out["body"]["preview"], "Push test hello")

                # 8. WAN /v1/events/stream SSE emits msg frame
                sse_req = urllib.request.Request(
                    f"{hub_url}/v1/events/stream?since=0&once=1",
                    headers={"Authorization": f"Bearer {tok}"},
                )
                with urllib.request.urlopen(sse_req, timeout=5) as sr:
                    self.assertEqual(sr.status, 200)
                    sse_text = sr.read(512).decode("utf-8", "replace")
                    self.assertIn("event: msg", sse_text)
                    self.assertIn("Push test hello", sse_text)
            finally:
                srv.shutdown()
                srv.server_close()
                hub.close()
                tw_srv.shutdown()
                tw_srv.server_close()
                bp_srv.shutdown()
                bp_srv.server_close()

        def test_standalone_no_beeper_mode(self) -> None:
            tok = "standalone_tok"
            tw_srv, tw_url, _ = self._start_mock_twilio()
            tw = TwilioSmsProvider(
                TwilioConfig(
                    account_sid="AC_UNIT_TEST",
                    caller_id="+15550003680",
                    auth_token="tok_unit",
                    api_base=tw_url,
                    poll_sec=0.0,
                )
            )
            tw.poll_now()
            hub = SiloMsgHub([tw], hub_token=tok, twilio_provider=tw)
            srv = make_hub_server("127.0.0.1", 0, hub)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            hub_url = f"http://127.0.0.1:{srv.server_address[1]}"
            try:
                st_acc, acc = self._http_json("GET", f"{hub_url}/v1/accounts", token=tok)
                self.assertEqual(st_acc, 200)
                self.assertEqual(len(acc["items"]), 1)
                self.assertEqual(acc["items"][0]["accountID"], TWILIO_ACCOUNT_ID)
                st_ch, ch = self._http_json("GET", f"{hub_url}/v1/chats?limit=6", token=tok)
                self.assertEqual(st_ch, 200)
                self.assertEqual(len(ch["items"]), 3)
            finally:
                srv.shutdown()
                srv.server_close()
                hub.close()
                tw_srv.shutdown()
                tw_srv.server_close()

        def test_inbound_only_403_gating_default(self) -> None:
            tok = "inbound_only_tok"
            tw_srv, tw_url, tw_posted = self._start_mock_twilio()
            tw = TwilioSmsProvider(
                TwilioConfig(
                    account_sid="AC_UNIT_TEST",
                    caller_id="+15550003680",
                    auth_token="tok_unit",
                    api_base=tw_url,
                    poll_sec=0.0,
                )
                # allow_send intentionally omitted to verify default False
            )
            self.assertFalse(tw.allow_send)
            tw.poll_now()
            hub = SiloMsgHub([tw], hub_token=tok, twilio_provider=tw)
            srv = make_hub_server("127.0.0.1", 0, hub)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            hub_url = f"http://127.0.0.1:{srv.server_address[1]}"
            try:
                st_h, health = self._http_json("GET", f"{hub_url}/health")
                self.assertEqual(st_h, 200)
                self.assertIs(health["twilio_outbound_enabled"], False)

                # Existing chat outbound blocked with exact 403 JSON
                st_m, body_m = self._http_json(
                    "POST", f"{hub_url}/v1/chats/tw_22395/messages", token=tok, body={"text": "blocked"}
                )
                self.assertEqual(st_m, 403)
                self.assertEqual(body_m, {"error": OUTBOUND_DISABLED_MSG})

                # Unknown tw_* chat outbound also blocked with 403 (never leaks existence)
                st_u, body_u = self._http_json(
                    "POST", f"{hub_url}/v1/chats/tw_15551234567/messages", token=tok, body={"text": "blocked"}
                )
                self.assertEqual(st_u, 403)
                self.assertEqual(body_u, {"error": OUTBOUND_DISABLED_MSG})

                # /v1/chats/start for twilio_sms blocked with exact 403 JSON (with or without messageText)
                st_s1, body_s1 = self._http_json(
                    "POST",
                    f"{hub_url}/v1/chats/start",
                    token=tok,
                    body={"accountID": TWILIO_ACCOUNT_ID, "user": {"phoneNumber": "+15552223333"}, "messageText": "hi"},
                )
                self.assertEqual(st_s1, 403)
                self.assertEqual(body_s1, {"error": OUTBOUND_DISABLED_MSG})

                st_s2, body_s2 = self._http_json(
                    "POST",
                    f"{hub_url}/v1/chats/start",
                    token=tok,
                    body={"accountID": TWILIO_ACCOUNT_ID, "user": {"phoneNumber": "+15552223333"}},
                )
                self.assertEqual(st_s2, 403)
                self.assertEqual(body_s2, {"error": OUTBOUND_DISABLED_MSG})

                # Zero outbound POSTs hit Twilio API
                self.assertEqual(len(tw_posted), 0)
            finally:
                srv.shutdown()
                srv.server_close()
                hub.close()
                tw_srv.shutdown()
                tw_srv.server_close()

        def test_sqlite_restart_persistence_dedup_and_log_redaction(self) -> None:
            import contextlib
            import io
            import tempfile

            tok = "persist_tok"
            tw_auth = "tw_wh_secret"
            webhook_url = "https://hub.example.test/twilio/sms"
            secret_phone = "+15558675309"
            secret_body = "SUPER_SECRET_OTP_777999"
            tw_srv, tw_url, _ = self._start_mock_twilio()
            with tempfile.TemporaryDirectory() as td:
                db_path = os.path.join(td, "sms_inbox.db")
                env_path = os.path.join(td, "twilio.env")
                with open(env_path, "w", encoding="utf-8") as fh:
                    fh.write(
                        "TWILIO_ACCOUNT_SID='AC_ENV_FILE_TEST'\n"
                        "export TWILIO_CALLER_ID=\"+15550003680\"\n"
                        f"TWILIO_AUTH_TOKEN={tw_auth}\n"
                        f"TWILIO_WEBHOOK_URL={webhook_url}\n"
                    )
                os.chmod(env_path, 0o600)
                parsed_env = load_env_file(env_path)
                self.assertEqual(parsed_env["TWILIO_ACCOUNT_SID"], "AC_ENV_FILE_TEST")
                self.assertEqual(parsed_env["TWILIO_CALLER_ID"], "+15550003680")
                self.assertEqual(parsed_env["TWILIO_AUTH_TOKEN"], tw_auth)

                cfg = TwilioConfig(
                    account_sid="AC_UNIT_TEST",
                    caller_id="+15550003680",
                    auth_token=tw_auth,
                    api_base=tw_url,
                    poll_sec=0.0,
                    webhook_url=webhook_url,
                )
                # Instance 1: ingest webhook + poll REST, verify WAL + 0600 + log redaction
                tw1 = TwilioSmsProvider(cfg, db_path=db_path)
                self.assertIsNotNone(tw1._store)
                self.assertEqual(tw1._store.journal_mode(), "wal")
                self.assertEqual(os.stat(db_path).st_mode & 0o777, 0o600)

                capture = io.StringIO()
                with contextlib.redirect_stdout(capture):
                    # First ingest same SID as mock REST poll (SM_IN_2) -> REST must dedup it cleanly
                    tw1.ingest_webhook_form({"MessageSid": "SM_IN_2", "From": "22395", "Body": "Code 424242"})
                    tw1.ingest_webhook_form({"MessageSid": "SM_PERSIST_1", "From": secret_phone, "Body": secret_body})
                    added = tw1.poll_now()
                logs = capture.getvalue()
                self.assertNotIn(secret_phone, logs)
                self.assertNotIn("5558675309", logs)
                self.assertNotIn(secret_body, logs)
                self.assertIn("***5309", logs)
                # Only SM_IN_1 and SM_ALNUM should be added (SM_IN_2 was already ingested via webhook)
                self.assertEqual(added, 2)
                for p in (db_path, f"{db_path}-wal", f"{db_path}-shm"):
                    if os.path.exists(p):
                        self.assertEqual(os.stat(p).st_mode & 0o777, 0o600)
                tw1.close()

                # Instance 2: restart against same SQLite DB; verify persisted messages, unread, and dedup
                tw2 = TwilioSmsProvider(cfg, db_path=db_path)
                try:
                    self.assertEqual(tw2.poll_now(), 0)
                    # Duplicate webhook after restart must not duplicate message or bump unread
                    tw2.ingest_webhook_form({"MessageSid": "SM_PERSIST_1", "From": secret_phone, "Body": secret_body})
                    chats = tw2.list_chats(10)
                    chat_ids = [c["id"] for c in chats]
                    self.assertIn("tw_15558675309", chat_ids)
                    persisted_chat = next(c for c in chats if c["id"] == "tw_15558675309")
                    self.assertEqual(list(persisted_chat.keys())[0], "id")
                    self.assertEqual(list(persisted_chat.keys())[-1], "preview")
                    self.assertEqual(persisted_chat["network"], "SMS")
                    self.assertEqual(persisted_chat["unreadCount"], 1)
                    self.assertEqual(persisted_chat["preview"]["text"], secret_body)
                    self.assertEqual(len(tw2.list_messages("tw_15558675309", 10)), 1)
                    # Mark read persists across restart too
                    tw2.close()
                    tw3 = TwilioSmsProvider(cfg, db_path=db_path)
                    try:
                        c3 = next(c for c in tw3.list_chats(10) if c["id"] == "tw_15558675309")
                        self.assertEqual(c3["unreadCount"], 0)
                    finally:
                        tw3.close()
                finally:
                    if tw2._store is not None:
                        tw2.close()
                # Also verify webhook-only provider (cfg=None) rejects bad sig & persists
                tw_wh = TwilioSmsProvider(
                    None,
                    db_path=db_path,
                    webhook_url=webhook_url,
                    webhook_auth_token=tw_auth,
                )
                hub = SiloMsgHub([tw_wh], hub_token=tok, twilio_provider=tw_wh)
                srv = make_hub_server("127.0.0.1", 0, hub)
                t = threading.Thread(target=srv.serve_forever, daemon=True)
                t.start()
                hub_url = f"http://127.0.0.1:{srv.server_address[1]}"
                try:
                    form = {"MessageSid": "SM_WH_ONLY", "From": "+15553334444", "Body": "Webhook only hi"}
                    raw = urllib.parse.urlencode(form).encode("utf-8")
                    bad_req = urllib.request.Request(
                        f"{hub_url}/twilio/sms",
                        data=raw,
                        method="POST",
                        headers={"Content-Type": "application/x-www-form-urlencoded", "X-Twilio-Signature": "bad"},
                    )
                    with self.assertRaises(urllib.error.HTTPError) as ctx:
                        urllib.request.urlopen(bad_req, timeout=5)
                    self.assertEqual(ctx.exception.code, 403)

                    sig_payload = webhook_url + "".join(f"{k}{form[k]}" for k in sorted(form))
                    good_sig = base64.b64encode(hmac.new(tw_auth.encode(), sig_payload.encode(), hashlib.sha1).digest()).decode()
                    ok_req = urllib.request.Request(
                        f"{hub_url}/twilio/sms",
                        data=raw,
                        method="POST",
                        headers={"Content-Type": "application/x-www-form-urlencoded", "X-Twilio-Signature": good_sig},
                    )
                    with urllib.request.urlopen(ok_req, timeout=5) as r:
                        self.assertEqual(r.status, 200)
                        self.assertIn("<Response/>", r.read().decode("utf-8"))
                    st_wh_c, wh_c = self._http_json("GET", f"{hub_url}/v1/chats?limit=10", token=tok)
                    self.assertEqual(st_wh_c, 200)
                    self.assertIn("tw_15553334444", [c["id"] for c in wh_c["items"]])
                finally:
                    srv.shutdown()
                    srv.server_close()
                    hub.close()
            tw_srv.shutdown()
            tw_srv.server_close()

        def test_backup_proxy_and_admin_blocked(self) -> None:
            seen: List[Tuple[str, str, str, bytes]] = []

            class _BackupHandler(http.server.BaseHTTPRequestHandler):
                def log_message(self, fmt: str, *args: Any) -> None:
                    del fmt, args

                def _handle(self, method: str) -> None:
                    n = int(self.headers.get("Content-Length") or "0")
                    body = self.rfile.read(n) if n > 0 else b""
                    seen.append((method, self.path, self.headers.get("X-Silo-Device", ""), body))
                    out = json.dumps({"ok": True, "method": method, "path": self.path}).encode("utf-8")
                    self.send_response(200)
                    self.send_header("Content-Type", "application/json")
                    self.send_header("ETag", '"e123"')
                    self.send_header("Content-Length", str(len(out)))
                    self.end_headers()
                    self.wfile.write(out)

                def do_GET(self) -> None: self._handle("GET")
                def do_POST(self) -> None: self._handle("POST")
                def do_PUT(self) -> None: self._handle("PUT")
                def do_DELETE(self) -> None: self._handle("DELETE")

            bk_srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), _BackupHandler)
            bk_url = f"http://127.0.0.1:{bk_srv.server_address[1]}"
            threading.Thread(target=bk_srv.serve_forever, daemon=True).start()
            hub = SiloMsgHub([], hub_token="tok-proxy-test")
            srv = make_hub_server("127.0.0.1", 0, hub, backup_upstream=bk_url)
            hub_url = f"http://127.0.0.1:{srv.server_address[1]}"
            threading.Thread(target=srv.serve_forever, daemon=True).start()
            try:
                hdrs = {"X-Silo-Device": "stallion", "X-Silo-Signature": "ab" * 64}
                for method, path, data in (
                    ("GET", "/v1/account", None),
                    ("POST", "/v1/query", b'{"type":"Wallet"}'),
                    ("PUT", "/v1/records/Wallet/r1?container=app", b"\xde\xad\xbe\xef"),
                    ("GET", "/v1/records/Wallet/r1?container=app", None),
                    ("DELETE", "/v1/records/Wallet/r1?container=app", None),
                ):
                    req = urllib.request.Request(hub_url + path, data=data, method=method, headers=hdrs)
                    with urllib.request.urlopen(req, timeout=5) as r:
                        self.assertEqual(r.status, 200)
                        self.assertEqual(r.headers.get("ETag"), '"e123"')
                        obj = json.loads(r.read().decode("utf-8"))
                        self.assertEqual(obj["method"], method)
                self.assertEqual(len(seen), 5)
                self.assertEqual(seen[2][3], b"\xde\xad\xbe\xef")
                # Admin control plane MUST stay blocked on the tunnel!
                for admin_method, admin_path in (
                    ("GET", "/admin/v1/status"),
                    ("POST", "/admin/v1/devices"),
                    ("DELETE", "/admin/v1/devices/stallion"),
                ):
                    req = urllib.request.Request(hub_url + admin_path, method=admin_method)
                    with self.assertRaises(urllib.error.HTTPError) as cm:
                        urllib.request.urlopen(req, timeout=5)
                    self.assertEqual(cm.exception.code, 404)
            finally:
                srv.shutdown()
                srv.server_close()
                hub.close()
                bk_srv.shutdown()
                bk_srv.server_close()

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestSiloMsgHub)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if res.wasSuccessful() else 1


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Silo Unified Messaging Hub (Beeper Client API v5)")
    ap.add_argument("--self-test", action="store_true", help="Run offline unit tests (zero network)")
    ap.add_argument("--check-twilio", action="store_true", help="List latest 10 Twilio messages (redacted)")
    ap.add_argument("--bind", default=DEFAULT_BIND, help=f"Listen address (default: {DEFAULT_BIND})")
    ap.add_argument("--port", type=int, default=DEFAULT_PORT, help=f"Listen port (default: {DEFAULT_PORT})")
    ap.add_argument("--beeper-url", default=DEFAULT_BEEPER_URL, help=f"Beeper Desktop API URL (default: {DEFAULT_BEEPER_URL})")
    ap.add_argument("--beeper-token-file", default=DEFAULT_BEEPER_TOKEN_FILE, help="Bearer token file (if BEEPER_TOKEN env unset)")
    ap.add_argument("--no-beeper", action="store_true", help="Disable Beeper Desktop passthrough (standalone mode)")
    ap.add_argument("--twilio-poll-sec", type=float, default=DEFAULT_TWILIO_POLL_SEC, help="Twilio poll interval seconds (0 disables)")
    ap.add_argument("--twilio-webhook-url", default=os.environ.get("TWILIO_WEBHOOK_URL", ""), help="Exact public webhook URL for X-Twilio-Signature validation")
    ap.add_argument("--twilio-env-file", default=DEFAULT_TWILIO_ENV_FILE, help="Optional Twilio env file (default: ~/.silo_twilio.env; empty disables)")
    ap.add_argument("--sms-db", default=DEFAULT_SMS_DB_PATH, help="SQLite SMS inbox path (0600, WAL; empty disables persistence)")
    ap.add_argument("--allow-twilio-send", action="store_true", help="Enable outbound Twilio SMS (default: inbound-only mode returns HTTP 403)")
    ap.add_argument("--push-poll-sec", type=float, default=3.0, help="Background event diff interval for /v1/events/{wait,stream}")
    ap.add_argument("--backup-upstream", default=DEFAULT_BACKUP_UPSTREAM, help=f"Loopback silo-backup worker upstream URL (default: {DEFAULT_BACKUP_UPSTREAM}; empty disables)")
    args = ap.parse_args(argv)

    if args.self_test:
        return _run_self_test()
    if args.check_twilio:
        return cmd_check_twilio(env_file=args.twilio_env_file)

    hub_token = load_hub_token(args.beeper_token_file)
    if not hub_token:
        print(
            "ERROR: No hub Bearer token configured.\n"
            f"Set BEEPER_TOKEN in env or ensure {args.beeper_token_file} exists.",
            file=sys.stderr,
        )
        return 2

    providers: List[MessagingProvider] = []
    if not args.no_beeper:
        providers.append(BeeperV5Provider(args.beeper_url, hub_token))

    tw_cfg = TwilioConfig.from_env(
        poll_sec=args.twilio_poll_sec,
        webhook_url=args.twilio_webhook_url,
        env_file=args.twilio_env_file,
    )
    resolved_wh_url, resolved_wh_auth = load_twilio_webhook_settings(
        webhook_url=args.twilio_webhook_url,
        env_file=args.twilio_env_file,
    )
    tw_db = args.sms_db.strip()
    tw_mode = "send-enabled" if args.allow_twilio_send else "inbound-only"
    tw_store_lbl = "sqlite" if tw_db else "memory"
    tw_prov: Optional[TwilioSmsProvider] = None
    if tw_cfg is not None:
        tw_prov = TwilioSmsProvider(
            tw_cfg,
            allow_send=args.allow_twilio_send,
            db_path=tw_db,
            webhook_url=resolved_wh_url,
            webhook_auth_token=resolved_wh_auth,
        )
        providers.append(tw_prov)
        tw_prov.start_polling()
        print(
            f"[HUB] Twilio SMS enabled for {mask_phone(tw_cfg.caller_id)} "
            f"(mode={tw_mode}, store={tw_store_lbl}, poll={tw_cfg.poll_sec}s)",
            flush=True,
        )
    elif resolved_wh_url or (tw_db and tw_db != ":memory:" and os.path.isfile(os.path.expanduser(tw_db))):
        tw_prov = TwilioSmsProvider(
            None,
            allow_send=args.allow_twilio_send,
            db_path=tw_db,
            webhook_url=resolved_wh_url,
            webhook_auth_token=resolved_wh_auth,
        )
        providers.append(tw_prov)
        print(
            f"[HUB] Twilio SMS webhook-only enabled (mode={tw_mode}, store={tw_store_lbl})",
            flush=True,
        )
    else:
        print("[HUB] Twilio SMS disabled (set TWILIO_ACCOUNT_SID + API key/auth token or --twilio-webhook-url to enable)", flush=True)

    if tw_prov is not None and tw_prov.webhook_url and not tw_prov.webhook_auth_token:
        print("[TWILIO] WARN: TWILIO_AUTH_TOKEN unset; webhook signature verification disabled", file=sys.stderr, flush=True)

    if not providers:
        print("ERROR: No messaging providers enabled (--no-beeper with no Twilio credentials).", file=sys.stderr)
        return 2

    hub = SiloMsgHub(providers, hub_token=hub_token, twilio_provider=tw_prov)
    hub.start_event_watcher(args.push_poll_sec)
    srv = make_hub_server(args.bind, args.port, hub, backup_upstream=args.backup_upstream)
    print(
        f"[HUB] Listening on http://{args.bind}:{srv.server_address[1]} "
        f"(providers={[p.name for p in providers]})",
        flush=True,
    )
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        print("\n[HUB] Shutting down...", flush=True)
        srv.server_close()
        hub.close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
