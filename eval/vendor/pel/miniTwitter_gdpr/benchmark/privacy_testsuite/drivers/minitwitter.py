"""
Performance-benchmark driver for miniTwitter_gdpr.

Scenarios
---------
  timeline          – GET the home timeline
  post_tweet        – POST a new tweet
  erase_tweet       – DELETE a specific tweet  (via /twit/delete/<uuid>/)
  right_to_info     – GET  /gdpr/request/access/  (Art. 15 access request)
  privacy_notices   – GET  /gdpr/notifications/
  give_consent      – POST /gdpr/consent/  (give consent for statistics)
  revoke_consent    – POST /gdpr/consent/  (revoke consent for statistics)

Each scenario is measured under every combination of:
  u  in {1, 10, 100}       users
  n  in {100, 1000, 10000}  total tweets
  c  in {none, statistics, statistics_ads}  consent level
"""

import os
import sys
import json
import signal
import shutil
import sqlite3
import random
from datetime import datetime
from pathlib import Path
from subprocess import Popen, PIPE, STDOUT, run as sp_run
from time import sleep, monotonic, time_ns
import uuid

import requests
from lorem_text import lorem
from random import randint
from tools import Task, Subtask

# Per-request HTTP timeout.  Without it, a request whose enforcer response
# never arrives blocks forever and the whole benchmark hangs (observed at
# u=1000, n=100000).  requests.Timeout is a RequestException, so scenario.run()
# already converts it into a printed error + None result.
REQ_TIMEOUT = 120

# ── Paths ────────────────────────────────────────────────────────────────
_DRIVER_DIR   = Path(__file__).resolve().parent            # drivers/
_SUITE_DIR    = _DRIVER_DIR.parent                         # privacy_testsuite/
_PROJECT_ROOT = _SUITE_DIR.parent.parent                   # miniTwitter_gdpr/
_SNAPSHOT_DIR = _SUITE_DIR / "db_snapshots"
_BASELINE_ROOT = _SUITE_DIR / "baseline" / "minitwitter_bl"  # stripped copy (no enforcement)

# ── URLs ─────────────────────────────────────────────────────────────────
BASE            = "http://127.0.0.1:8000"
LOGIN_URL       = f"{BASE}/accounts/login/"
TIMELINE_URL    = f"{BASE}/"
POST_TWEET_URL  = f"{BASE}/post/twit/"
DELETE_TWEET_URL = f"{BASE}/twit/delete/"          # + <uuid>/
ACCESS_URL      = f"{BASE}/gdpr/request/access/"
NOTIFICATIONS_URL = f"{BASE}/gdpr/notifications/"
CONSENT_URL     = f"{BASE}/gdpr/consent/"

# ── Constants ────────────────────────────────────────────────────────────
CONFIGS        = [(1, 100), (10, 1000), (100, 10000), (1000, 100000)]   # (users, tweets)
CONSENT_LEVELS = ["none"]#, "statistics", "statistics_ads"]

# Fields sharded in data-parallel mode (policy "parallel_data_<N>").  Each is
# hashed into <N> buckets by enfguard's -data-groups flag.
DATA_GROUP_FIELDS = ("Read.id",)# "Read.owner")


def _parse_policy(policy):
    """Map a policy string to (is_parallel, aggressivity, data_buckets).

    'parallel_<N>'      → event split with aggressivity N
    'parallel_data_<N>' → data split on DATA_GROUP_FIELDS into N buckets each
    anything else       → non-parallel
    """
    if not policy or not policy.startswith("parallel"):
        return False, None, None
    parts = policy.split("_")
    if len(parts) > 2 and parts[1] == "data":
        return True, None, int(parts[2])
    if len(parts) > 1:
        return True, int(parts[1]), None
    return True, None, None


def _parallel_suffix(aggressivity, data_buckets):
    """Snapshot-directory suffix matching prepare_databases.py."""
    if data_buckets is not None:
        return f"_parallel_data_{data_buckets}"
    if aggressivity is not None:
        return f"_parallel_{aggressivity}"
    return "_parallel"


def _data_groups_spec(num_buckets):
    """Build the -data-groups spec string, e.g. 'Read.id:4,Read.owner:4'."""
    return ",".join(f"{field}:{num_buckets}" for field in DATA_GROUP_FIELDS)


# =========================================================================
#  Scenario
# =========================================================================

class Scenario:

    def __init__(self, sc, app_cmd, database, policy, consent, env=None,
                 project_root=None):
        self.sc = sc
        self.app_cmd = app_cmd
        self.database = database          # path to the *live* DB used by Django
        self.policy = policy
        self.consent = consent            # consent level tag
        self.env = env or dict(os.environ)
        self.project_root = project_root or _PROJECT_ROOT
        self.log_filename = None
        self.proc = None
        self.u = None
        self.n = None
        self._is_parallel, self._aggressivity, self._data_buckets = _parse_policy(policy)
        self._session_pool: dict[str, requests.Session] = {}

    # ── helpers ──────────────────────────────────────────────────────
    def _snapshot_path(self):
        return _SNAPSHOT_DIR / f"db_u{self.u}_n{self.n}_c{self.consent}.sqlite3"

    def _state_snapshot_path(self):
        tag = f"u{self.u}_n{self.n}_c{self.consent}"
        if self._is_parallel:
            suffix = _parallel_suffix(self._aggressivity, self._data_buckets)
            return _SNAPSHOT_DIR / f"state_{tag}{suffix}"   # directory of group files
        return _SNAPSHOT_DIR / f"state_{tag}.bin"

    def _restore_db(self):
        """Copy the pre-built snapshot (DB + enforcer state) over live files."""
        src = self._snapshot_path()
        assert src.exists(), f"Snapshot not found: {src}"
        # Drop any WAL/SHM/journal sidecars left by the previous config's server.
        # They belong to a *different* database; if left in place, SQLite replays
        # them against the freshly-copied snapshot on next open and reports
        # "database disk image is malformed" (a 500 on the first request).
        for sidecar in ("-wal", "-shm", "-journal"):
            p = Path(self.database + sidecar)
            if p.exists():
                p.unlink()
        shutil.copy2(src, self.database)

        state_src = self._state_snapshot_path()

        if self._is_parallel:
            # Remove any stale group state files, then restore from snapshot dir.
            for old in self.project_root.glob("enfflash.state_group*"):
                old.unlink()
            single = self.project_root / "enfflash.state"
            if single.exists():
                single.unlink()
            if state_src.is_dir():
                for f in state_src.glob("enfflash.state_group*"):
                    shutil.copy2(f, self.project_root / f.name)
            # The timer resumes its clock from `last_proactive_ts + 1` read out of
            # the file named by `-state` (enfflash.state); see instrlib/timer.py.
            # In parallel mode the enforcer only writes per-group files, so that
            # file is absent and the timer restarts at 0 while the enforcer
            # resumes at ts=N.  Every tick @0..@N-1 is then "stale" (<= the
            # enforcer's restored clock) and yields no response, leaving the read
            # queue permanently ~N entries behind — i.e. ~N seconds of latency on
            # every request.  Synthesize enfflash.state from a group file so the
            # timer resumes in lockstep with the enforcer.
            group0 = self.project_root / "enfflash.state_group0"
            if group0.exists():
                try:
                    with open(group0) as gf:
                        gstate = json.load(gf)
                    resume_ts = gstate.get("last_proactive_ts")
                    if resume_ts is None:
                        resume_ts = gstate.get("current_ts")
                    if resume_ts is not None:
                        with open(single, "w") as sf:
                            json.dump({"last_proactive_ts": resume_ts}, sf)
                except Exception as e:
                    print(f"[minitwit] WARNING: could not synthesize timer state "
                          f"from {group0.name}: {e}")
        else:
            state_dst = self.project_root / "enfflash.state"
            if state_src.exists():
                shutil.copy2(state_src, state_dst)
            elif state_dst.exists():
                state_dst.unlink()

    # Sessions (cookies) survive server restarts: Django stores them in the
    # DB, and each config restores the same DB snapshot.  Re-logging-in all
    # users on every server start costs ~1.8 s/user (2 enforcement
    # roundtrips per request at ~200 ms), i.e. ~30 min at u=1000 — paid 7+
    # times per config without this cache.
    _session_cookie_cache: dict[tuple, dict[str, str]] = {}

    def _user_session(self, i):
        session = requests.Session()
        cached = self._session_cookie_cache.get((self.u, self.n, self.consent, i))
        if cached is not None:
            session.cookies.update(cached)
            return session
        r = session.get(LOGIN_URL, timeout=REQ_TIMEOUT)
        csrf = session.cookies.get("csrftoken")
        r = session.post(LOGIN_URL, data={
            "username": f"user{i}",
            "password": "password",
            "csrfmiddlewaretoken": csrf,
        }, timeout=REQ_TIMEOUT)
        assert r.ok, f"Login failed for user{i}: {r.status_code}"
        self._session_cookie_cache[(self.u, self.n, self.consent, i)] = dict(session.cookies)
        return session

    def _random_user_session(self):
        username = f"user{randint(0, self.u - 1)}"
        return self._session_pool[username]

    def _build_sessions(self):
        """Log in as every user once and cache the sessions for measurement reuse."""
        self._session_pool = {
            f"user{i}": self._user_session(i) for i in range(self.u)
        }

    def _pick_random_tweet_id(self):
        """Return a random tweet UUID from the live database."""
        db = sqlite3.connect(self.database)
        ids = [r[0] for r in db.execute(
            "SELECT id FROM twitt_twit ORDER BY RANDOM() LIMIT 1").fetchall()]
        db.close()
        return ids[0] if ids else None

    # ── lifecycle ────────────────────────────────────────────────────
    def initialize(self, config):
        self.u, self.n = config
        pref = f"minitwit.init (sc={self.sc}, u={self.u}, n={self.n}, c={self.consent})"

        with Task(pref, "Restoring database snapshot"):
            self._restore_db()

        log_dir = _SUITE_DIR / "logs" / "multi_runs"
        log_dir.mkdir(parents=True, exist_ok=True)
        ts = datetime.now().strftime("%Y%m%d_%H%M%S")
        self.log_filename = str(log_dir / f"{ts}_{self.sc}_{self.consent}_{self.policy}.log")
        self._start_server()

    def _start_server(self):
        pref = f"minitwit.init (sc={self.sc}, u={self.u}, n={self.n})"
        with Task(pref, "Starting Django server"):
            # Kill anything already on port 8000
            sp_run(["fuser", "-k", "8000/tcp"],
                   stdout=PIPE, stderr=PIPE)
            sleep(0.5)
            self._log_fh = open(self.log_filename, "a")
            # Own process group, so that _kill_server also kills the enforcer.
            self.proc = Popen(self.app_cmd, stdin=PIPE,
                              stdout=self._log_fh, stderr=STDOUT, text=True,
                              cwd=str(self.project_root), env=self.env,
                              start_new_session=True)
            # In parallel mode every HTTP request is dispatched to all
            # sub-enforcers before returning, so the first response can take
            # tens of seconds.  Use a much larger per-request timeout and
            # overall deadline to avoid a false "server not ready" failure.
            if self._is_parallel:
                self._wait_until_ready(timeout=300.0, request_timeout=60)
            else:
                self._wait_until_ready()
        self._build_sessions()

    def _wait_until_ready(self, timeout=60.0, request_timeout=3):
        """Poll the login page until the server answers, so a crashed enforcer
        (which leaves request handlers blocked forever) surfaces as a clear
        error here instead of an indefinite hang during measurement."""
        deadline = monotonic() + timeout
        while monotonic() < deadline:
            if self.proc.poll() is not None:
                raise RuntimeError(
                    f"Django server exited during startup (rc={self.proc.returncode}). "
                    f"See {self.log_filename}"
                )
            try:
                r = requests.get(LOGIN_URL, timeout=request_timeout)
                if r.status_code == 200:
                    return
            except requests.RequestException:
                pass  # not up yet (connection refused) or handler blocked (timeout)
            sleep(0.5)
        raise RuntimeError(
            f"Django server did not become ready within {timeout:.0f}s — the "
            f"enforcer likely failed to start (check the signature/formula pair). "
            f"See {self.log_filename}"
        )

    def _kill_server(self):
        """Kill the server's whole process group.  Killing only the server would
        leave the Enfflash child running until it sees EOF; it then saves its
        state to enfflash.state, possibly over the snapshot state that
        _restore_db has just put there for the next measurement."""
        try:
            os.killpg(self.proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        self.proc.wait()

    def continue_(self):
        """Between repeated measurements – for erase_tweet we must restore."""
        if self.sc == "erase_tweet":
            # The tweet we deleted is gone; restore DB and restart server
            self._kill_server()
            self._log_fh.close()
            self._restore_db()
            self._start_server()

    def finalize(self):
        with Task("minitwit.finalize", "Killing Django server"):
            if self.proc:
                self._kill_server()
                self.proc = None
            if hasattr(self, '_log_fh') and self._log_fh:
                self._log_fh.close()
                self._log_fh = None
            # Make sure port is freed
            sp_run(["fuser", "-k", "8000/tcp"], stdout=PIPE, stderr=PIPE)
            sleep(0.5)

    def is_process_running(self):
        return self.proc is not None and self.proc.poll() is None

    # ── measurement ──────────────────────────────────────────────────
    def run(self):
        result_base = {"sc": self.sc, "u": self.u, "n": self.n,
                       "c": self.consent}

        if not self.is_process_running():
            print("Django server is not running!")
            return None

        try:
            if self.sc == "timeline":
                return self._run_timeline(result_base)
            elif self.sc == "post_tweet":
                return self._run_post_tweet(result_base)
            elif self.sc == "erase_tweet":
                return self._run_erase_tweet(result_base)
            elif self.sc == "right_to_info":
                return self._run_right_to_info(result_base)
            elif self.sc == "privacy_notices":
                return self._run_privacy_notices(result_base)
            elif self.sc == "give_consent":
                return self._run_give_consent(result_base)
            elif self.sc == "revoke_consent":
                return self._run_revoke_consent(result_base)
        except requests.exceptions.RequestException as e:
            print(f"Request error in {self.sc}: {e}")
            return None

    # ── individual workflows ─────────────────────────────────────────
    def _run_timeline(self, base):
        with Task("run", 'Scenario "timeline"'):
            s = self._random_user_session()
            r = s.get(TIMELINE_URL, timeout=REQ_TIMEOUT)
            assert r.ok
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_post_tweet(self, base):
        with Task("run", 'Scenario "post_tweet"'):
            s = self._random_user_session()
            csrf = s.cookies.get("csrftoken")
            txt = lorem.paragraph()[:137] + "..."
            r = s.post(POST_TWEET_URL, data={
                "content": txt,
                "twit_uid": str(uuid.uuid4()),  
                "csrfmiddlewaretoken": csrf,
            }, allow_redirects=False, timeout=REQ_TIMEOUT)
            assert r.status_code == 302, f"post_tweet failed: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_erase_tweet(self, base):
        with Task("run", 'Scenario "erase_tweet"'):
            twit_id = self._pick_random_tweet_id()
            if twit_id is None:
                print("No tweets to delete")
                return None
            db = sqlite3.connect(self.database)
            author_id = db.execute(
                "SELECT author_id FROM twitt_twit WHERE id=?", (twit_id,)
            ).fetchone()[0]
            username = db.execute(
                "SELECT username FROM twitt_user WHERE id=?", (author_id,)
            ).fetchone()[0]
            db.close()

            s = self._session_pool[username]
            csrf = s.cookies.get("csrftoken")
            url = f"{DELETE_TWEET_URL}{twit_id}/"
            r = s.post(url, data={"csrfmiddlewaretoken": csrf},
                       allow_redirects=False, timeout=REQ_TIMEOUT)
            assert r.status_code == 302, f"erase_tweet failed: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_right_to_info(self, base):
        with Task("run", 'Scenario "right_to_info"'):
            s = self._random_user_session()
            r = s.get(ACCESS_URL, timeout=REQ_TIMEOUT)
            assert r.ok
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_privacy_notices(self, base):
        with Task("run", 'Scenario "privacy_notices"'):
            s = self._random_user_session()
            r = s.get(NOTIFICATIONS_URL, timeout=REQ_TIMEOUT)
            assert r.ok
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_give_consent(self, base):
        with Task("run", 'Scenario "give_consent"'):
            s = self._random_user_session()
            csrf = s.cookies.get("csrftoken")
            r = s.post(CONSENT_URL, data={
                "give_consent": "statistics",
                "csrfmiddlewaretoken": csrf,
            }, allow_redirects=False, timeout=REQ_TIMEOUT)
            assert r.status_code == 302, f"give_consent failed: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}

    def _run_revoke_consent(self, base):
        with Task("run", 'Scenario "revoke_consent"'):
            s = self._random_user_session()
            csrf = s.cookies.get("csrftoken")
            r = s.post(CONSENT_URL, data={
                "revoke_consent": "statistics",
                "csrfmiddlewaretoken": csrf,
            }, allow_redirects=False, timeout=REQ_TIMEOUT)
            assert r.status_code == 302, f"revoke_consent failed: {r.status_code}"
            return {**base, "t": r.elapsed.total_seconds()}


# =========================================================================
#  Application
# =========================================================================

class Application:

    # Use the *same* interpreter that runs the benchmark (sys.executable) rather
    # than a bare "python3" from PATH.  Otherwise the Django subprocess can pick
    # up a different interpreter without Django installed, which raises
    # ModuleNotFoundError on import; the instrlib timer/reader threads are
    # non-daemon and keep the process alive, so the crash masquerades as the
    # server "hanging" in _wait_until_ready instead of exiting cleanly.
    app_cmd  = [sys.executable, "manage.py", "runserver", "127.0.0.1:8000", "--noreload"]

    # Default enforcer path matching the project Makefile (ENFGUARD ?= ~/Git/whyenf/enfguard)
    enfguard_exe = str(Path.home() / "Git" / "whyenf" / "enfguard")

    def start(self, policy, exe):
        self.policy = policy
        self.is_baseline = (policy == "baseline")
        self.is_parallel, self.aggressivity, self.data_buckets = _parse_policy(policy)
        self._project_root = _BASELINE_ROOT if self.is_baseline else _PROJECT_ROOT
        self.database = str(self._project_root / "db.sqlite3")
        self._base_cmd = list(self.app_cmd)
        self._env = dict(os.environ)
        if not self.is_baseline:
            self._env["INSTRLIB_EXE"] = exe if exe else self.enfguard_exe
            self._env["ENFFLASH_PARALLEL"] = "1" if self.is_parallel else "0"
            # The policy has  f S g  with operands of different free variables,
            # which enfflash only accepts with -fix-since.
            self._env.setdefault("INSTRLIB_EXTRA_ARGS", "-fix-since")
            if self.aggressivity is not None:
                self._env["ENFFLASH_AGGRESSIVITY"] = str(self.aggressivity)
            if self.data_buckets is not None:
                self._env["ENFFLASH_DATA_GROUPS"] = _data_groups_spec(self.data_buckets)
        with Task("minitwit.start", "Preparing evaluation"):
            pass   # DB preparation is per-snapshot, handled in Scenario.initialize

    def stop(self):
        with Task("minitwit.stop", "Evaluation finished"):
            pass

    def scenarios(self, policy):
        with Task("minitwit.scenarios", "Building scenario list"):
            cmd = list(self._base_cmd)
            env = dict(self._env)
            if not self.is_baseline and policy and policy != "uninstrumented":
                # "parallel" and "parallel_N" are enforcement modes, not formula
                # names — fall back to the default formula for those.
                formula_name = "minitwit_gdpr" if self.is_parallel else policy
                env["INSTRLIB_FORMULA"] = f"policies/{formula_name}.mfotl"
                # The signature must declare every predicate used by the
                # formula. Prefer the formula's own .sig; only fall back
                # to consent.sig for formulas that don't ship a dedicated one.
                # (Pairing e.g. minitwit_gdpr.mfotl with consent.sig makes the
                # enforcer crash on an undeclared predicate such as `Read`,
                # which in turn hangs every request.)
                policy_sig = self._project_root / "policies" / f"{formula_name}.sig"
                env["INSTRLIB_SIG"] = (
                    f"policies/{formula_name}.sig" if policy_sig.exists()
                    else "policies/consent.sig"
                )

            scenario_names = [
                "timeline",
                "post_tweet",
                #"erase_tweet",
                "right_to_info",
                "privacy_notices",
                "give_consent",
                "revoke_consent",
            ]

            scenarios = []
            for sc_name in scenario_names:
                for consent in CONSENT_LEVELS:
                    scenarios.append(
                        Scenario(sc_name, cmd, self.database, policy, consent,
                                 env, project_root=self._project_root)
                    )
        return scenarios

    def configurations(self):
        with Task("minitwit.configurations", "Building configurations"):
            configs = list(CONFIGS)
        return configs

    def dep_vars(self):
        return ["t"]

    def indep_vars(self):
        return ["sc", "u", "n", "c"]
