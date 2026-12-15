"""
Performance-benchmark driver for event_platform.

Compares authorization backends on identical workloads:
  policy == "cedar"   → baseline/event_platform_cedar/src/    (cedarpy, synchronous ABAC)
  policy == "dogwood" → baseline/event_platform_dogwood/src/  (Dogwood, temporal Cedar)
  policy == "mfotl"   → event_platform/src/                   (EnfGuard, temporal MFOTL)

Scenarios
---------
  view_events      – GET /events       (read list, per-event privacy checks)
  view_profile     – GET /profile      (read own profile)
  create_event     – POST /create_event (write + state events in MFOTL)
  join_event       – GET /join/<id>    (add as requester)
  accept_request   – GET /accept_request/<t>/<e> (manager accepts, needs state in MFOTL)
  grant_consent    – POST /grant_consent (JSON, consent write)
  revoke_consent   – DELETE /revoke_consent (JSON, consent revocation)
  analyze_event    – GET /analyze/<id> (admin analytics, per-attendant privacy checks)

Each scenario × configuration × consent level.

Prerequisites
-------------
  Run prepare_databases_ep.py first to build snapshots in db_snapshots_ep/.
"""

import os
import signal
import re
import shutil
import sqlite3
from datetime import datetime
from pathlib import Path
from subprocess import Popen, PIPE, STDOUT, run as sp_run
from time import sleep
from random import randint

import requests
from lorem_text import lorem
from tools import Task

# Per-request HTTP timeout (seconds).  Without it, a request whose enforcer
# response never arrives blocks forever and the whole benchmark hangs.
# requests.Timeout is a RequestException, so run() converts it into a printed
# error + None result instead of an indefinite hang.
REQ_TIMEOUT = 300


# ── Paths ─────────────────────────────────────────────────────────────────
_DRIVER_DIR   = Path(__file__).resolve().parent
_SUITE_DIR    = _DRIVER_DIR.parent
_BENCH_DIR    = _SUITE_DIR.parent
_EP_ROOT      = _BENCH_DIR.parent                           # event_platform/ (MFOTL version)
_CEDAR_ROOT   = _SUITE_DIR / "baseline" / "event_platform_cedar"
_DOGWOOD_ROOT = _SUITE_DIR / "baseline" / "event_platform_dogwood"
_SNAPSHOT_DIR = _SUITE_DIR / "db_snapshots_ep"

# ── URLs ──────────────────────────────────────────────────────────────────
BASE               = "http://127.0.0.1:5000"
LOGIN_URL          = f"{BASE}/user/sign-in"
EVENTS_URL         = f"{BASE}/events"
PROFILE_URL        = f"{BASE}/profile"
CREATE_EVENT_URL   = f"{BASE}/create_event"
JOIN_URL           = f"{BASE}/join"
ACCEPT_URL         = f"{BASE}/accept_request"
GRANT_CONSENT_URL  = f"{BASE}/grant_consent"
REVOKE_CONSENT_URL = f"{BASE}/revoke_consent"
ANALYZE_URL        = f"{BASE}/analyze"

# ── Parameter space ───────────────────────────────────────────────────────
CONFIGS        = [(1, 10), (10, 100), (100, 1000), (1000, 10000), (10000, 100000)]   # (users, events)
# EP_USERS=1,10,100 restricts the measured configurations to these user counts.
if os.environ.get("EP_USERS"):
    _users = {int(x) for x in os.environ["EP_USERS"].split(",")}
    CONFIGS = [(u, n) for (u, n) in CONFIGS if u in _users]
CONSENT_LEVELS = ["none"]#, "analytics"]

# ── Default enforcer path ─────────────────────────────────────────────────
_DEFAULT_ENFGUARD = str(Path.home() / "Git" / "whyenf" / "enfguard")

# ── Flask run command (executed from src/) ────────────────────────────────
_FLASK_CMD = [
    "/usr/bin/python3.12", "-m", "flask", "--app", "app",
    "run", "--no-reload", "--host", "127.0.0.1", "--port", "5000",
]

# view_events renders every event, so its latency grows with n for every
# enforcer (184 s at n = 10000 events): it is not measured beyond this size.
VIEW_EVENTS_MAX_N = 100000

# Scenarios that consume DB state and must be restored between measurements
_DESTRUCTIVE_SCENARIOS = {"join_event", "accept_request"}

# Scenarios measured (the views of Table 3).  join_event and accept_request are
# implemented below but not measured: they are not in the paper's table, and
# restoring the database after each of their requests restarts the server.
ACTIVE_SCENARIOS = [
    "view_events",
    "view_profile",
    "create_event",
    "grant_consent",
    "revoke_consent",
    "analyze_event",
]


# =========================================================================
#  Helpers
# =========================================================================

def _extract_csrf(html: str) -> str:
    """Extract Flask-WTF CSRF token from a rendered HTML form."""
    m = re.search(r'name="csrf_token"[^>]*value="([^"]+)"', html)
    if not m:
        m = re.search(r'value="([^"]+)"[^>]*name="csrf_token"', html)
    return m.group(1) if m else ""


def _kill_port(port: int = 5000):
    sp_run(["fuser", "-k", f"{port}/tcp"], stdout=PIPE, stderr=PIPE)
    sleep(0.5)


def _wait_for_server(url: str, timeout: int = 120) -> bool:
    for _ in range(timeout):
        sleep(1)
        try:
            r = requests.get(url, timeout=2)
            if r.status_code < 500:
                return True
        except requests.ConnectionError:
            pass
    return False


# =========================================================================
#  Scenario
# =========================================================================

class Scenario:

    def __init__(self, sc, app_cmd, database, policy, consent,
                 env=None, cwd=None, state_file=None):
        self.sc         = sc
        self.app_cmd    = app_cmd
        self.database   = Path(database)
        self.policy     = policy
        self.consent    = consent
        self.env        = env or dict(os.environ)
        self.cwd        = cwd
        self.state_file = Path(state_file) if state_file else None

        self.proc         = None
        self._log_fh      = None
        self.log_filename = None
        self.u            = None
        self.n            = None

        # Scenario-specific cached DB state
        self._accept_target_id = None
        self._accept_event_id  = None
        self._join_username    = None
        self._join_event_id    = None

    # ── snapshots ──────────────────────────────────────────────────────
    def _snapshot_path(self) -> Path:
        return _SNAPSHOT_DIR / f"ep_u{self.u}_n{self.n}_c{self.consent}.sqlite3"

    def _restore_db(self):
        src = self._snapshot_path()
        assert src.exists(), f"Snapshot not found: {src}\n  Run prepare_databases_ep.py first."
        self.database.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, self.database)
        if self.state_file and self.state_file.exists():
            self.state_file.unlink()

    # ── DB introspection ───────────────────────────────────────────────
    def _query_db(self, sql, params=()):
        conn = sqlite3.connect(self.database)
        row = conn.execute(sql, params).fetchone()
        conn.close()
        return row

    def _find_accept_pair(self):
        """Cache the first (target_id, event_id) in the requesters table."""
        row = self._query_db("SELECT person_id, event_id FROM reqs LIMIT 1")
        if row:
            self._accept_target_id, self._accept_event_id = row
        else:
            self._accept_target_id = self._accept_event_id = None

    def _find_join_target(self):
        """Cache a regular user and an event they can join."""
        row = self._query_db("""
            SELECT p.id, p.username FROM person p
            JOIN user_roles ur ON ur.user_id = p.id
            JOIN role r ON r.id = ur.role_id
            WHERE r.name = 'REGULARUSER'
            LIMIT 1
        """)
        self._join_username  = row[1] if row else None
        row2 = self._query_db("SELECT id FROM event LIMIT 1")
        self._join_event_id = row2[0] if row2 else None

    # ── server lifecycle ───────────────────────────────────────────────
    def _start_server(self):
        pref = f"ep.{self.policy} (sc={self.sc}, u={self.u}, n={self.n})"
        with Task(pref, "Starting Flask server"):
            _kill_port()
            log_dir = _SUITE_DIR / "logs" / "ep"
            log_dir.mkdir(parents=True, exist_ok=True)
            ts = datetime.now().strftime("%Y%m%d_%H%M%S")
            self.log_filename = str(
                log_dir / f"{ts}_{self.sc}_{self.consent}_{self.policy}.log"
            )
            self._log_fh = open(self.log_filename, "a")
            # Own process group, so that _stop_server also kills the enforcer
            # the app spawns (see there).
            self.proc = Popen(
                self.app_cmd, stdin=PIPE,
                stdout=self._log_fh, stderr=STDOUT, text=True,
                cwd=str(self.cwd), env=self.env, start_new_session=True,
            )
            # At startup the app rebuilds the enforcer state from the DB, one
            # query per event relation: minutes for the largest configuration.
            wait = 120 if self.n <= 10000 else 3600
            ok = _wait_for_server(LOGIN_URL, timeout=wait)
            if not ok:
                raise RuntimeError(f"Flask server did not start within {wait}s (policy={self.policy})")

    def _stop_server(self):
        # Kill the whole process group: killing only the app would leave the
        # Enfflash child running until it sees EOF, and it then saves its state
        # to enfflash.state, possibly after the next scenario has deleted that
        # file, which would start the next enforcer from this one's state.
        if self.proc:
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            self.proc.wait()
            self.proc = None
        if self._log_fh:
            self._log_fh.close()
            self._log_fh = None
        _kill_port()

    # ── lifecycle ──────────────────────────────────────────────────────
    def skip(self, config) -> bool:
        return self.sc == "view_events" and config[1] > VIEW_EVENTS_MAX_N

    def initialize(self, config):
        self.u, self.n = config
        pref = f"ep.init (sc={self.sc}, u={self.u}, n={self.n}, c={self.consent})"
        with Task(pref, "Restoring DB snapshot"):
            self._restore_db()
        self._start_server()
        if self.sc == "accept_request":
            self._find_accept_pair()
        elif self.sc == "join_event":
            self._find_join_target()

    def continue_(self):
        """Between repeated measurements; restore state for destructive scenarios."""
        if self.sc in _DESTRUCTIVE_SCENARIOS:
            self._stop_server()
            self._restore_db()
            self._start_server()
            if self.sc == "accept_request":
                self._find_accept_pair()

    def finalize(self):
        with Task(f"ep.finalize ({self.policy})", "Stopping Flask server"):
            self._stop_server()
            sleep(0.5)

    def is_process_running(self) -> bool:
        return self.proc is not None and self.proc.poll() is None

    # ── authentication ─────────────────────────────────────────────────
    def _login(self, username: str) -> requests.Session:
        s = requests.Session()
        r = s.get(LOGIN_URL, timeout=REQ_TIMEOUT)
        csrf = _extract_csrf(r.text)
        r = s.post(LOGIN_URL, data={
            "username": username,
            "password": "Password1",
            "csrf_token": csrf,
        }, allow_redirects=True, timeout=REQ_TIMEOUT)
        assert r.ok, f"Login failed for {username}: {r.status_code}"
        return s

    def _admin_session(self) -> requests.Session:
        return self._login("user0")

    def _regular_session(self) -> requests.Session:
        """Log in as a random regular user (falls back to user0 for u=1)."""
        if self.u > 1:
            idx = randint(1, self.u - 1)
            return self._login(f"user{idx}")
        return self._admin_session()

    # ── measurement dispatch ───────────────────────────────────────────
    def run(self):
        result_base = {"sc": self.sc, "u": self.u, "n": self.n, "c": self.consent}
        if not self.is_process_running():
            print(f"  [!] Flask server not running for sc={self.sc}")
            return None
        try:
            dispatch = {
                "view_events":    self._run_view_events,
                "view_profile":   self._run_view_profile,
                "create_event":   self._run_create_event,
                #"join_event":     self._run_join_event,
                #"accept_request": self._run_accept_request,
                "grant_consent":  self._run_grant_consent,
                "revoke_consent": self._run_revoke_consent,
                "analyze_event":  self._run_analyze_event,
            }
            fn = dispatch.get(self.sc)
            return fn(result_base) if fn else None
        except requests.exceptions.RequestException as exc:
            print(f"  [!] Request error in {self.sc}: {exc}")
            return None

    # ── individual scenarios ───────────────────────────────────────────
    def _run_view_events(self, base):
        with Task("run", '"view_events"'):
            s = self._regular_session()
            r = s.get(EVENTS_URL, timeout=REQ_TIMEOUT)
            assert r.ok, f"view_events: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_view_profile(self, base):
        with Task("run", '"view_profile"'):
            s = self._regular_session()
            r = s.get(PROFILE_URL, timeout=REQ_TIMEOUT)
            assert r.ok, f"view_profile: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_create_event(self, base):
        with Task("run", '"create_event"'):
            s = self._admin_session()
            r = s.post(CREATE_EVENT_URL, data={
                "title": lorem.words(3),
                "description": lorem.sentence(),
            }, allow_redirects=False, timeout=REQ_TIMEOUT)
            assert r.status_code in (200, 302), f"create_event: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_join_event(self, base):
        with Task("run", '"join_event"'):
            if not self._join_event_id or not self._join_username:
                print("  [!] No suitable user/event for join_event; skipping")
                return None
            s = self._login(self._join_username)
            r = s.get(f"{JOIN_URL}/{self._join_event_id}", allow_redirects=False,
                      timeout=REQ_TIMEOUT)
            assert r.status_code in (200, 302), f"join_event: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_accept_request(self, base):
        with Task("run", '"accept_request"'):
            if not self._accept_target_id or not self._accept_event_id:
                print("  [!] No requester in DB for accept_request; skipping")
                return None
            s = self._admin_session()
            r = s.get(
                f"{ACCEPT_URL}/{self._accept_target_id}/{self._accept_event_id}",
                allow_redirects=False,
                timeout=REQ_TIMEOUT,
            )
            assert r.status_code in (200, 302), f"accept_request: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_grant_consent(self, base):
        with Task("run", '"grant_consent"'):
            s = self._regular_session()
            r = s.post(GRANT_CONSENT_URL, json={
                "purpose":       "Analytics",
                "class_name":    "Person",
                "property_name": "gender",
            }, allow_redirects=False, timeout=REQ_TIMEOUT)
            assert r.status_code in (200, 302), f"grant_consent: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_revoke_consent(self, base):
        with Task("run", '"revoke_consent"'):
            s = self._regular_session()
            r = s.delete(REVOKE_CONSENT_URL, json={
                "purpose":       "Analytics",
                "class_name":    "Person",
                "property_name": "gender",
            }, timeout=REQ_TIMEOUT)
            assert r.ok, f"revoke_consent: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_analyze_event(self, base):
        with Task("run", '"analyze_event"'):
            if not self.n:
                return None
            event_id = randint(1, self.n)
            s = self._admin_session()
            r = s.get(f"{ANALYZE_URL}/{event_id}", timeout=REQ_TIMEOUT)
            assert r.ok, f"analyze_event: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}


# =========================================================================
#  Application
# =========================================================================

class Application:

    def start(self, policy: str, exe: str | None):
        self.policy   = policy
        self.is_cedar = (policy == "cedar")
        self.is_dogwood = (policy == "dogwood")
        # The baselines keep their state in the DB (Cedar) or in memory
        # (Dogwood, re-primed from the DB at startup); only EnfGuard has a
        # state file.
        self.is_baseline = self.is_cedar or self.is_dogwood

        if self.is_cedar:
            self._root = _CEDAR_ROOT
        elif self.is_dogwood:
            self._root = _DOGWOOD_ROOT
        else:
            self._root = _EP_ROOT

        self._src   = self._root / "src"
        self._state = self._root / "enfflash.state"

        self._env = dict(os.environ)

        if self.is_baseline:
            # Cedar's instance/ dir may be root-owned from Docker.
            # Use a writable working copy in _SNAPSHOT_DIR and override via env var.
            self._database = _SNAPSHOT_DIR / f"_{policy}_working.db"
            self._env["SQLALCHEMY_DATABASE_URI"] = f"sqlite:///{self._database.absolute()}"
        else:
            self._database = self._src / "instance" / "app.db"
            enfguard = exe or _DEFAULT_ENFGUARD
            existing_pythonpath = self._env.get("PYTHONPATH", "")
            pythonpath = str(_EP_ROOT.parent) + (":" + existing_pythonpath if existing_pythonpath else "")
            self._env.update({
                "INSTRLIB_EXE":     enfguard,
                "INSTRLIB_SIG":     "../policies/event_platform.sig",
                "INSTRLIB_FORMULA": "../policies/event_platform.mfotl",
                "INSTRLIB_FUNC":    "../policies/gdpr.py",
                "INSTRLIB_LOG":     "../log",
                "INSTRLIB_STATE":   "../enfflash.state",
                "PYTHONPATH":       pythonpath,
            })

        with Task(f"ep.start ({policy})", "Preparing evaluation"):
            pass

    def stop(self):
        with Task(f"ep.stop ({self.policy})", "Evaluation finished"):
            pass

    def scenarios(self, policy: str):
        scenarios = []
        for sc_name in ACTIVE_SCENARIOS:
            for consent in CONSENT_LEVELS:
                scenarios.append(Scenario(
                    sc          = sc_name,
                    app_cmd     = list(_FLASK_CMD),
                    database    = str(self._database),
                    policy      = policy,
                    consent     = consent,
                    env         = dict(self._env),
                    cwd         = str(self._src),
                    state_file  = str(self._state) if not self.is_baseline else None,
                ))
        return scenarios

    def configurations(self):
        return list(CONFIGS)

    def dep_vars(self):
        return ["t"]

    def indep_vars(self):
        return ["sc", "u", "n", "c"]
