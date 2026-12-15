# Event platform — Dogwood baseline

The event platform with its access-control and privacy policy enforced by
[Dogwood](https://github.com/dogwood-policy/dogwood), AWS's extension of Cedar
with past-time temporal conditions (`since`, `formerly`, aggregations) over an
event history.

Unlike the Cedar baseline (`../event_platform_cedar`), which decides each
request from the entities serialized from the database, this baseline enforces
the same policy as the MFOTL version (`event_platform/policies/event_platform.mfotl`),
including the consent rules (`Read`/`Collect`/`Write` need a consent not revoked
since), which Cedar cannot express.

## Layout

- `src/` — the Flask application.  Apart from `enforcer.py`, it is the MFOTL
  version (`event_platform/src/`) with the same enforcement points; only the
  imports and the database URI (overridable by `SQLALCHEMY_DATABASE_URI`)
  differ.
- `src/enforcer.py` — `log_events`, same interface as the EnfGuard enforcer:
  access-control and privacy checks are Dogwood decision (`request`) events,
  state changes (`BecameManager`, `Consent`, …) are history (`state`) events.
- `src/dogwood/` — the Dogwood policy:
  - `event_platform.dw`: translation of the MFOTL policy.  Dogwood's temporal
    language has no disjunction, so each disjunct is a separate `permit`;
    `(¬Left) S[0,∞) Became` becomes `!Left since within 36500d Became`
    (Dogwood windows are mandatory).
  - `event_platform.cedarschema`: one action per predicate of
    `policies/event_platform.sig`, with its arguments as `context.input`.
  - `event_platform.dwschema`: the event schema (`request`/`state` kinds,
    no principal pin, `max_window = 36500d`).
- `dogwood_py/` — a minimal PyO3 binding of Dogwood's reference authorizer
  (`InMemoryTemporalEngine` with leaf slicing), pinned to commit `996d756`.

## Build

    make binding     # builds src/dogwood_py.abi3.so (needs cargo)
    make validate    # needs the `dogwood` CLI

## Running

From `event_platform/`:

    python3 benchmark/privacy_testsuite/privacy_test.py event_platform \
        -f benchmark/privacy_testsuite/output -p dogwood

or by hand, from `src/`: `python3 -m flask --app app run`.

Dogwood's reference interpreter keeps the whole history in memory and
re-evaluates each temporal condition over it; every decision event is added to
the history too, so latency grows with the number of requests served.
