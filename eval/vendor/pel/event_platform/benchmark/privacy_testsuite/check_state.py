#!/usr/bin/env python3
"""Pre-flight check: each variant's enforcement state is rebuilt from the
restored snapshot at every server start, and nothing survives a stop.

For the enforcing variants (mfotl = Enfflash, dogwood), two consecutive
restore/start/stop cycles on (u, n) = (10, 100), checking that
  * the regular user1 is denied /analyze/1 (role REGULARUSER, from the DB),
  * the admin user0 is allowed /analyze/1 (role ADMIN, from the DB),
  * no Enfflash process survives the stop, and no enfflash.state is left over
    when the next server starts.
Exits with status 1 on any failure.  Run from event_platform/.
"""
import subprocess
import sys
from pathlib import Path

SUITE = Path(__file__).resolve().parent
sys.path.insert(0, str(SUITE))
from drivers.event_platform import Application, ANALYZE_URL  # noqa: E402

ENFFLASH = str(Path.home() / "Git/whyenf/_build/default/bin/enfflash.exe")


def enforcer_processes():
    """Enforcers of this app: the compiler front end (with the app's signature)
    or the Rust engine it execs into (process name `enfflash`)."""
    pids = set()
    for args in (["pgrep", "-f", "policies/event_platform.sig"], ["pgrep", "-x", "enfflash"]):
        out = subprocess.run(args, capture_output=True, text=True).stdout
        pids.update(p for p in out.split() if p)
    return sorted(pids)


def denied(page: str) -> bool:
    return "not allowed" in page.lower() or "denied" in page.lower()


def main() -> int:
    failures = []
    for policy in ["mfotl", "dogwood"]:
        app = Application()
        app.start(policy, ENFFLASH)
        sc = next(s for s in app.scenarios(policy) if s.sc == "view_events")
        for cycle in (1, 2):
            sc.initialize((10, 100))
            try:
                if sc.state_file is not None and sc.state_file.exists():
                    failures.append(f"{policy} cycle {cycle}: stale {sc.state_file} at start")
                regular = sc._login("user1").get(f"{ANALYZE_URL}/1").text
                admin = sc._login("user0").get(f"{ANALYZE_URL}/1").text
                ok = denied(regular) and not denied(admin)
                print(f"[check_state] {policy} cycle {cycle}: regular denied={denied(regular)}, "
                      f"admin denied={denied(admin)} -> {'ok' if ok else 'FAIL'}")
                if not ok:
                    failures.append(f"{policy} cycle {cycle}: wrong decisions")
            finally:
                sc.finalize()
            left = enforcer_processes()
            if left:
                failures.append(f"{policy} cycle {cycle}: enforcer processes left after stop: {left}")
        app.stop()
    for f in failures:
        print(f"[check_state] FAIL: {f}")
    print(f"[check_state] {'OK' if not failures else 'FAILED'}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
