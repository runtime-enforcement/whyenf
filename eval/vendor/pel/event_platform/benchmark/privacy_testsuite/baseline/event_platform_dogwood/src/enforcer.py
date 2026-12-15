"""
Enforcement instrumentation for the event_platform policy, backed by Dogwood.

Same interface as the EnfGuard enforcer of the MFOTL version (event_platform/
src/enforcer.py), so that project.py is unchanged: events are the predicates
of policies/event_platform.sig.  The Dogwood translation of the MFOTL policy
is in dogwood/event_platform.dw.

  * Suppressable events (access-control and privacy checks) are Dogwood
    `request` events: each is authorized against the history so far and
    reported as suppressed if denied.
  * Observable events (BecameManager, ..., Consent, Revoke) are Dogwood
    `state` events: they only extend the history.

Dogwood cannot cause events, so there are no causation handlers.

Like instrlib's Logger (used by the MFOTL version), results are cached for
CACHE_TIMEOUT seconds per list of events, so the two are compared on equal
terms; INSTRLIB_CACHE=0 turns the cache off for both.
"""

import os
import threading
import time
from typing import List

from dogwood_py import Authorizer


_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'dogwood')


def _read(name):
    with open(os.path.join(_DIR, name), encoding='utf-8') as f:
        return f.read()


# Argument names of each predicate, in the order of policies/event_platform.sig.
SIGNATURE = {
    # ── Structural access-control events (suppressable) ──────────────────
    'ReadPersonEmail':         ['reader', 'owner'],
    'ReadPersonGender':        ['reader', 'owner'],
    'ReadPersonOwnData':       ['reader', 'owner'],
    'ReadCategorySubscribers': ['reader', 'cat'],
    'ReadEventRequesters':     ['reader', 'event'],
    'UpdatePersonName':        ['updater', 'target'],
    'UpdatePersonRole':        ['updater', 'target'],
    'UpdateEventCore':         ['updater', 'event'],
    'UpdateEventCategories':   ['updater', 'event', 'cat'],
    'PromoteManager':          ['promoter', 'target', 'event'],
    'DemoteManager':           ['demoter', 'target', 'event'],
    'RemoveAttendant':         ['remover', 'target', 'event'],
    'AcceptRequest':           ['accepter', 'target', 'event'],
    'RejectRequest':           ['rejecter', 'target', 'event'],
    'AddModerator':            ['adder', 'target', 'cat'],
    'RemoveModerator':         ['remover', 'target', 'cat'],
    'CreateCategory':          ['creator'],
    'DeleteCategory':          ['deleter', 'cat'],
    'UpdateCategoryName':      ['updater', 'cat'],
    'CreateAd':                ['creator'],
    'DeleteAd':                ['deleter', 'ad'],
    'UpdateAdContent':         ['updater', 'ad'],
    'AnalyzeEvent':            ['analyzer', 'event'],
    'RecommendEvents':         ['user'],
    'SendMassAd':              ['sender', 'target', 'cat'],
    # ── Privacy events (suppressable) ────────────────────────────────────
    'Collect':                 ['activity', 'data', 'owner', 'purpose'],
    'Read':                    ['id', 'owner', 'activity', 'purpose', 'user'],
    'Write':                   ['id', 'owner', 'activity', 'purpose', 'user'],
    # ── State events (observable) ────────────────────────────────────────
    'Consent':                 ['user', 'purpose'],
    'Revoke':                  ['user', 'purpose'],
    'BecameAttendant':         ['user', 'event'],
    'BecameModerator':         ['user', 'cat'],
    'BecameOwner':             ['user', 'event'],
    'BecameManager':           ['user', 'event'],
    'BecameRequester':         ['user', 'event'],
    'BecameSubscriber':        ['user', 'cat'],
    'HasRole':                 ['user', 'role'],
    'LeftAttendant':           ['user', 'event'],
    'LeftManager':             ['user', 'event'],
    'LeftModerator':           ['user', 'cat'],
    'LeftOwner':               ['user', 'event'],
    'LeftRequester':           ['user', 'event'],
    'LeftSubscriber':          ['user', 'cat'],
    'LostRole':                ['user', 'role'],
    'PersonalData':            ['d', 'ds'],
}

STATE_EVENTS = {
    'Consent', 'Revoke',
    'BecameAttendant', 'BecameModerator', 'BecameOwner', 'BecameManager',
    'BecameRequester', 'BecameSubscriber', 'HasRole',
    'LeftAttendant', 'LeftManager', 'LeftModerator', 'LeftOwner',
    'LeftRequester', 'LeftSubscriber', 'LostRole', 'PersonalData',
}


class PolicyEvent:
    """An event `name(args)` (same constructor as instrlib.event.Event)."""

    def __init__(self, name: str, *args):
        self.name = name
        self.args = args


authorizer = Authorizer(
    _read('event_platform.dw'),
    _read('event_platform.cedarschema'),
    _read('event_platform.dwschema'),
)
_lock = threading.Lock()

CACHE_TIMEOUT = 10
CACHE_ENABLED = os.environ.get('INSTRLIB_CACHE', '1').lower() not in ('0', 'off', 'false', 'no')
_cache = {}


def log_events(events: List[PolicyEvent]):
    """
    Send *events* to Dogwood and return (suppressed_flag, suppressed_event_names).
    """
    key = tuple(sorted({(e.name, tuple(str(a) for a in e.args)) for e in events}))
    t = time.time()
    if CACHE_ENABLED:
        hit = _cache.get(key)
        if hit is not None and hit[0] + CACHE_TIMEOUT > t:
            return hit[1]
    suppressed = set()
    now = int(t)
    with _lock:
        for e in events:
            fields = list(zip(SIGNATURE[e.name], (str(a) for a in e.args)))
            if e.name in STATE_EVENTS:
                authorizer.observe(e.name, fields, now)
            elif not authorizer.is_authorized(e.name, fields, now):
                suppressed.add(e.name)
    result = (bool(suppressed), suppressed)
    if CACHE_ENABLED:
        _cache[key] = (t, result)
    return result
