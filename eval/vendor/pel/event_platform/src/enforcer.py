"""
Enforcement instrumentation for the event_platform policy.

Maps application-level actions to MFOTL policy events understood by the
EnfGuard enforcement engine.  The schema covers both structural access-control
events (derived from the Cedar policy) and consent-based GDPR events, as
defined in policies/event_platform.mfotl.
"""

import os
import threading
from typing import Any, Dict, List

from instrlib.event import Event
from instrlib.pdp import EnfGuard
from instrlib.logger import Logger
from instrlib.pep import InstrumentationMapping, PEP
from instrlib.schema import Schema


# =========================================================================
#  SETTINGS  (can be overridden via environment variables)
# =========================================================================

INSTRLIB_EXE     = os.environ.get('INSTRLIB_EXE',     './enfguard')
INSTRLIB_FORMULA = os.environ.get('INSTRLIB_FORMULA', 'policies/event_platform.mfotl')
INSTRLIB_SIG     = os.environ.get('INSTRLIB_SIG',     'policies/event_platform.sig')
INSTRLIB_FUNC    = os.environ.get('INSTRLIB_FUNC',    'policies/gdpr.py')
INSTRLIB_LOG     = os.environ.get('INSTRLIB_LOG',     'log')
INSTRLIB_STATE   = os.environ.get('INSTRLIB_STATE',   'enfflash.state')


# =========================================================================
#  SUPPRESSION HANDLERS
#
#  Structural events return None on suppression so the caller can raise
#  SecurityException.  Privacy events (Read/Write/Collect/Consent/Revoke)
#  also return None so the caller can raise PrivacyException or return
#  RESTRICTED.
# =========================================================================

def _suppress_none(orig, event_args, response, *a, **kw):
    return None


def _suppress_write(orig, event_args, response, *a, **kw):
    return orig


# =========================================================================
#  SCHEMA
# =========================================================================

schema = Schema()

# ── Structural access-control events (suppressable) ──────────────────────
schema.add('ReadPersonEmail',        [str, str])        # reader, owner
schema.add('ReadPersonGender',       [str, str])        # reader, owner
schema.add('ReadPersonOwnData',      [str, str])        # reader, owner
schema.add('ReadCategorySubscribers',[str, str])        # reader, cat
schema.add('ReadEventRequesters',    [str, str])        # reader, event
schema.add('UpdatePersonName',       [str, str])        # updater, target
schema.add('UpdatePersonRole',       [str, str])        # updater, target
schema.add('UpdateEventCore',        [str, str])        # updater, event
schema.add('UpdateEventCategories',  [str, str, str])   # updater, event, cat
schema.add('PromoteManager',         [str, str, str])   # promoter, target, event
schema.add('DemoteManager',          [str, str, str])   # demoter, target, event
schema.add('RemoveAttendant',        [str, str, str])   # remover, target, event
schema.add('AcceptRequest',          [str, str, str])   # accepter, target, event
schema.add('RejectRequest',          [str, str, str])   # rejecter, target, event
schema.add('AddModerator',           [str, str, str])   # adder, target, cat
schema.add('RemoveModerator',        [str, str, str])   # remover, target, cat
schema.add('CreateCategory',         [str])             # creator
schema.add('DeleteCategory',         [str, str])        # deleter, cat
schema.add('UpdateCategoryName',     [str, str])        # updater, cat
schema.add('CreateAd',               [str])             # creator
schema.add('DeleteAd',               [str, str])        # deleter, ad
schema.add('UpdateAdContent',        [str, str])        # updater, ad
schema.add('AnalyzeEvent',           [str, str])        # analyzer, event
schema.add('RecommendEvents',        [str])             # user
schema.add('SendMassAd',             [str, str, str])   # sender, target, cat

# ── Privacy / consent events (suppressable) ──────────────────────────────
schema.add('Collect',  [str, str, str, str])            # activity, data, owner, purpose
schema.add('Consent',  [str, str])                      # user, purpose
schema.add('Read',     [str, str, str, str, str])       # id, owner, activity, purpose, user
schema.add('Revoke',   [str, str])                      # user, purpose
schema.add('Write',    [str, str, str, str, str])       # id, owner, activity, purpose, user

# ── Relationship state events (observable) ───────────────────────────────
schema.add('BecameAttendant',  [str, str])
schema.add('BecameModerator',  [str, str])
schema.add('BecameOwner',      [str, str])
schema.add('BecameManager',    [str, str])
schema.add('BecameRequester',  [str, str])
schema.add('BecameSubscriber', [str, str])
schema.add('HasRole',          [str, str])
schema.add('LeftAttendant',    [str, str])
schema.add('LeftManager',      [str, str])
schema.add('LeftModerator',    [str, str])
schema.add('LeftOwner',        [str, str])
schema.add('LeftRequester',    [str, str])
schema.add('LeftSubscriber',   [str, str])
schema.add('LostRole',         [str, str])
schema.add('PersonalData',     [str, str])
schema.add('TP',               [int])


# =========================================================================
#  PDP / PEP
# =========================================================================

_suppress_none_events = [
    'ReadPersonEmail', 'ReadPersonGender', 'ReadPersonOwnData',
    'ReadCategorySubscribers', 'ReadEventRequesters',
    'UpdatePersonName', 'UpdatePersonRole',
    'UpdateEventCore', 'UpdateEventCategories',
    'PromoteManager', 'DemoteManager', 'RemoveAttendant',
    'AcceptRequest', 'RejectRequest',
    'AddModerator', 'RemoveModerator',
    'CreateCategory', 'DeleteCategory', 'UpdateCategoryName',
    'CreateAd', 'DeleteAd', 'UpdateAdContent',
    'AnalyzeEvent', 'RecommendEvents', 'SendMassAd',
    'Collect', 'Consent', 'Read', 'Revoke',
]

suppression_handlers: Dict[str, Any] = {name: _suppress_none for name in _suppress_none_events}
suppression_handlers['Write'] = _suppress_write

causation_handlers: Dict[str, Any] = {}

instrumentation_mapping = InstrumentationMapping({}, ignore_other=True)

pep = PEP(
    suppression_handlers    = suppression_handlers,
    causation_handlers      = causation_handlers,
    instrumentation_mapping = instrumentation_mapping,
)

pdp = EnfGuard(
    INSTRLIB_EXE,
    INSTRLIB_SIG,
    INSTRLIB_FORMULA,
    log_file   = INSTRLIB_LOG,
    func       = INSTRLIB_FUNC,
    state_file = INSTRLIB_STATE,
)

logger = Logger(pep, schema, pdp)

# Launch the enforcer process and its timer/writer/reader threads (the Django
# apps do this in manage.py; Flask has no such hook, so do it on import).  Must
# follow Logger(), which gives the PDP its PEP.
pdp.start_threads()


# =========================================================================
#  PUBLIC API  (used by project.py)
# =========================================================================

def log_events(events: List[Event]):
    """
    Send *events* to the MFOTL enforcer and return (suppressed_flag, suppressed_event_names).

    If the enforcer is not running or times out, returns (False, set()) so the
    application continues without enforcement.
    """
    if not events:
        return False, set()
    flag = threading.Event()
    try:
        result = logger.log(events, flag, False)
        flag.wait(timeout=2.0)
        if result is None:
            return False, set()
        cau_flag, sup_flag, cau_events, sup_events = result
        if cau_flag:
            _invoke_causations(cau_events)
        return sup_flag, sup_events
    except Exception as exc:
        print(f"[Enforcer] Error: {exc}", flush=True)
        return False, set()


def _invoke_causations(cau_events):
    for event_name in cau_events:
        handler = pep.cau_event_map.get(event_name)
        if handler:
            args_list = logger.cau_enc.get(event_name, [])
            handler([{'name': event_name, 'args': list(a)} for a in args_list])
