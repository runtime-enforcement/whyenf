from flask import request
from flask_user import current_user, login_required
from model import db, Person, Role, Event, Category, Purpose, Ad, AnyPurpose, FunctionalPurpose, MarketingPurpose, AnalyticsPurpose, CorePurpose, RecommendEventsPurpose, TargetedMarketingPurpose, MassMarketingPurpose, InsightsPurpose, StatsPurpose, Log, MODERATOR, ADMIN, REGULARUSER
from dto import PersonDTO, EventDTO, CategoryDTO, RoleDTO, AdDTO, LogDTO, RESTRICTED
import hashlib
import random
import sys
import time

from instrlib.event import Event as PolicyEvent
from enforcer import log_events


# =========================================================================
#  EXCEPTIONS
# =========================================================================

class SecurityException(Exception):
    def __init__(self, msg='Not allowed', page='sec_error.html', params={}):
        self.msg = msg
        self.page = page
        self.params = params


class PrivacyException(Exception):
    def __init__(self, msg='Not allowed', page='priv_error.html', params={}):
        self.msg = msg
        self.page = page
        self.params = params


# =========================================================================
#  PRIVACY INPUT  (for the /policy consent page)
# =========================================================================

PRIVACY_INPUT = {
    AnyPurpose: {
        "data": [("Person", "name"), ("Person", "manages")],
        "children": {
            MarketingPurpose: {
                "data": [],
                "children": {
                    MassMarketingPurpose: {
                        "data": [("Category", "name")],
                        "children": {},
                        "constraintDesc": "Sent only to subscribers of categories you moderate",
                    }
                },
            }
        },
    },
    FunctionalPurpose: {
        "data": [("Person", "email")],
        "children": {},
        "constraintDesc": "Used for account-related communication only",
    },
    AnalyticsPurpose: {
        "data": [("Person", "gender"), ("Event", "attendants")],
        "children": {},
        "constraintDesc": "Used to generate aggregate statistics",
    },
    RecommendEventsPurpose: {
        "data": [("Person", "subscriptions"), ("Person", "attends")],
        "children": {},
        "constraintDesc": "Used only for recommending events to you",
    },
}


# =========================================================================
#  ENFORCEMENT HELPERS
# =========================================================================

def _emit(*triples):
    """Emit observable state-change events (never suppressable)."""
    events = [PolicyEvent(name, *[str(a) for a in args]) for name, *args in triples]
    log_events(events)


def _access_ok(event_name, *args):
    """Emit a suppressable structural event; return True if allowed."""
    sup_flag, sup_events = log_events([PolicyEvent(event_name, *[str(a) for a in args])])
    return not (sup_flag and event_name in sup_events)


def _check_security(event_name, *args):
    """Emit a suppressable structural event; raise SecurityException if denied."""
    if not _access_ok(event_name, *args):
        raise SecurityException('Access denied')


def _privacy_ok(id, owner, activity, purpose, user):
    """Emit a Read event; return True if consent is present."""
    sup_flag, sup_events = log_events(
        [PolicyEvent('Read', *[str(id), str(owner), activity, purpose, str(user)])]
    )
    return not (sup_flag and 'Read' in sup_events)


# =========================================================================
#  FLASK-PRINCIPAL HOOK
# =========================================================================

def on_identity_loaded(sender, identity):
    pass


# =========================================================================
#  CONSENT HOOKS  (called from app.py)
# =========================================================================

def on_consent_given(user_id, purpose_name):
    _emit(('Consent', str(user_id), purpose_name))


def on_consent_revoked(user_id, purpose_name):
    _emit(('Revoke', str(user_id), purpose_name))


# =========================================================================
#  INIT  – prime the MFOTL enforcer with current DB state
# =========================================================================

def init():
    # The relations are loaded in batches (selectinload), not one query per
    # event: with 100000 events, lazy loading made start-up take minutes.
    from sqlalchemy.orm import selectinload
    from model import Consent as ConsentModel
    for person in Person.query.options(selectinload(Person.roles)).all():
        if person.role:
            _emit(('HasRole', str(person.id), person.role.name))
    for event in Event.query.options(
            selectinload(Event.owner), selectinload(Event.managedBy),
            selectinload(Event.attendants), selectinload(Event.requesters)).all():
        if event.owner:
            _emit(('BecameOwner', str(event.owner.id), str(event.id)))
        for m in event.managedBy:
            _emit(('BecameManager', str(m.id), str(event.id)))
        for a in event.attendants:
            _emit(('BecameAttendant', str(a.id), str(event.id)))
        for r in event.requesters:
            _emit(('BecameRequester', str(r.id), str(event.id)))
    for cat in Category.query.options(
            selectinload(Category.moderators), selectinload(Category.subscribers)).all():
        for m in cat.moderators:
            _emit(('BecameModerator', str(m.id), str(cat.id)))
        for s in cat.subscribers:
            _emit(('BecameSubscriber', str(s.id), str(cat.id)))
    for c in ConsentModel.query.options(selectinload(ConsentModel.purpose)).all():
        _emit(('Consent', str(c.person_id), c.purpose.name))


# =========================================================================
#  DTO CLEANING  – enforce read access per the MFOTL policy
# =========================================================================

def clean_Person(_caller, _self, deep=False):
    if not _caller.is_authenticated:
        for attr in ('name', 'surname', 'role', 'gender', 'email',
                     'events', 'attends', 'manages', 'requests', 'subscriptions'):
            setattr(_self, attr, RESTRICTED)
        return _self

    uid = str(_caller.id)
    sid = str(_self.id)

    # name / surname / role / moderates: permitted for any authenticated user (Cedar: unconditional)

    # gender
    if not _access_ok('ReadPersonGender', uid, sid):
        _self.gender = RESTRICTED

    # email
    if not _access_ok('ReadPersonEmail', uid, sid):
        _self.email = RESTRICTED

    # own-data fields
    if not _access_ok('ReadPersonOwnData', uid, sid):
        _self.events = RESTRICTED
        _self.attends = RESTRICTED
        _self.manages = RESTRICTED
        _self.requests = RESTRICTED
        _self.subscriptions = RESTRICTED

    if deep:
        if _self.events is not RESTRICTED:
            _self.events = [clean_Event(_caller, EventDTO.copy(Event.query.get(e.id))) for e in _self.events]
        if _self.attends is not RESTRICTED:
            _self.attends = [clean_Event(_caller, EventDTO.copy(Event.query.get(e.id))) for e in _self.attends]
        if _self.manages is not RESTRICTED:
            _self.manages = [clean_Event(_caller, EventDTO.copy(Event.query.get(e.id))) for e in _self.manages]
        if _self.requests is not RESTRICTED:
            _self.requests = [clean_Event(_caller, EventDTO.copy(Event.query.get(e.id))) for e in _self.requests]
        if _self.subscriptions is not RESTRICTED:
            _self.subscriptions = [
                clean_Category(_caller, CategoryDTO.copy(Category.query.get(c.id)))
                for c in _self.subscriptions
            ]
        _self.moderates = [
            clean_Category(_caller, CategoryDTO.copy(Category.query.get(c.id)))
            for c in _self.moderates
        ]

    return _self


def clean_Event(_caller, _self, deep=False):
    # title / description / owner / categories / attendants / managedBy: always visible
    if not _caller.is_authenticated:
        _self.attendants = RESTRICTED
        _self.requesters = RESTRICTED
        return _self

    uid = str(_caller.id)
    eid = str(_self.id)

    # requesters: managers only
    if not _access_ok('ReadEventRequesters', uid, eid):
        _self.requesters = RESTRICTED

    if deep:
        _self.owner = clean_Person(_caller, PersonDTO.copy(Person.query.get(_self.owner.id)))
        if _self.attendants is not RESTRICTED:
            _self.attendants = [
                clean_Person(_caller, PersonDTO.copy(Person.query.get(p.id)))
                for p in _self.attendants
            ]
        if _self.requesters is not RESTRICTED:
            _self.requesters = [
                clean_Person(_caller, PersonDTO.copy(Person.query.get(p.id)))
                for p in _self.requesters
            ]
        _self.managedBy = [
            clean_Person(_caller, PersonDTO.copy(Person.query.get(p.id)))
            for p in _self.managedBy
        ]
        _self.categories = [
            clean_Category(_caller, CategoryDTO.copy(Category.query.get(c.id)))
            for c in _self.categories
        ]

    return _self


def clean_Category(_caller, _self, deep=False):
    # name / events / moderators: always visible
    if not _caller.is_authenticated:
        _self.subscribers = RESTRICTED
        return _self

    uid = str(_caller.id)
    cid = str(_self.id)

    # subscribers: category moderators only
    if not _access_ok('ReadCategorySubscribers', uid, cid):
        _self.subscribers = RESTRICTED

    if deep:
        _self.events = [
            clean_Event(_caller, EventDTO.copy(Event.query.get(e.id)))
            for e in _self.events
        ]
        if _self.subscribers is not RESTRICTED:
            _self.subscribers = [
                clean_Person(_caller, PersonDTO.copy(Person.query.get(p.id)))
                for p in _self.subscribers
            ]
        _self.moderators = [
            clean_Person(_caller, PersonDTO.copy(Person.query.get(p.id)))
            for p in _self.moderators
        ]

    return _self


def clean_Ad(_caller, _self, deep=False):
    # content is visible to everyone (Cedar: read_Ad_content always permitted)
    return _self


# =========================================================================
#  VIEW FUNCTIONS
# =========================================================================

def main():
    user = PersonDTO.copy(current_user)
    user = clean_Person(current_user, user, deep=True)
    recommended = _recommend_events(user) if user.is_authenticated else RESTRICTED
    return {'user': user, 'recommended_events': recommended}


@login_required
def users():
    all_users = PersonDTO.copies(Person.query.all())
    return {'users': [clean_Person(current_user, u, deep=True) for u in all_users]}


@login_required
def user(id):
    u = PersonDTO.copy(Person.query.get(id))
    u = clean_Person(current_user, u, deep=True)
    roles = RoleDTO.copies(Role.query.all())
    return {'user': u, 'roles': roles}


@login_required
def profile():
    user = PersonDTO.copy(current_user)
    user = clean_Person(current_user, user, deep=True)

    manages = []
    for event in (user.manages if user.manages is not RESTRICTED else []):
        e = EventDTO.copy(Event.query.get(event.id))
        manages.append(clean_Event(current_user, e, deep=True))
    user.manages = manages

    attends = []
    for event in (user.attends if user.attends is not RESTRICTED else []):
        e = EventDTO.copy(Event.query.get(event.id))
        attends.append(clean_Event(current_user, e, deep=True))
    user.attends = attends

    subscriptions = []
    for cat in (user.subscriptions if user.subscriptions is not RESTRICTED else []):
        c = CategoryDTO.copy(Category.query.get(cat.id))
        c = clean_Category(current_user, c, deep=True)
        subscriptions.append(c)
    user.subscriptions = subscriptions

    ad = _get_personalized_ad(user) if user.is_authenticated else None
    return {'user': user, 'ad': ad}


@login_required
def update_user():
    u = Person.query.get(request.form['id'])
    uid = str(current_user.id)
    tid = str(u.id)

    if request.form['name'] and u.name != request.form['name']:
        _check_security('UpdatePersonName', uid, tid)
        u.name = request.form['name']

    if request.form['surname'] and u.surname != request.form['surname']:
        _check_security('UpdatePersonName', uid, tid)
        u.surname = request.form['surname']

    if request.form['email'] and u.email != request.form['email']:
        # Cedar has no permit rule for update_Person_email → always denied
        raise SecurityException('Not allowed to update email')

    new_gender = request.form['gender'] or None
    if new_gender != u.gender:
        # Cedar has no permit rule for update_Person_gender → always denied
        raise SecurityException('Not allowed to update gender')

    if u.role.name != request.form['role']:
        _check_security('UpdatePersonRole', uid, tid)
        old_role = u.role.name
        new_role = request.form['role']
        u.role = Role.query.filter_by(name=new_role).first()
        db.session.flush()
        _emit(('LostRole', tid, old_role), ('HasRole', tid, new_role))

    db.session.commit()
    return request.form['id']


@login_required
def join(id):
    event = Event.query.get(id)
    uid = str(current_user.id)
    eid = str(event.id)
    if current_user.id not in [p.id for p in event.requesters]:
        # Cedar: add_Event_requesters always permitted for authenticated users (self-request)
        p = Person.query.get(current_user.id)
        event.requesters.append(p)
        db.session.commit()
        _emit(('BecameRequester', uid, eid))


@login_required
def leave(id):
    event = Event.query.get(id)
    uid = str(current_user.id)
    eid = str(event.id)
    if current_user.id in [p.id for p in event.attendants]:
        _check_security('RemoveAttendant', uid, uid, eid)
        p = Person.query.get(current_user.id)
        event.attendants.remove(p)
        db.session.commit()
        _emit(('LeftAttendant', uid, eid))


def events():
    all_events = EventDTO.copies(Event.query.all())
    all_events = [clean_Event(current_user, e, deep=True) for e in all_events]
    cats = CategoryDTO.copies(Category.query.all())
    cats = [clean_Category(current_user, c, deep=True) for c in cats]
    return {'events': all_events, 'categories': cats}


@login_required
def create_event():
    # Cedar: create_Event permitted for any authenticated Person
    event = Event()
    event.owner = current_user
    event.managedBy.append(current_user)
    event.attendants.append(current_user)
    event.title = request.form['title']
    event.description = request.form['description']
    for cid in request.form.getlist('categories'):
        event.categories.append(Category.query.get(cid))
    db.session.add(event)
    db.session.commit()
    uid = str(current_user.id)
    eid = str(event.id)
    _emit(
        ('BecameOwner',     uid, eid),
        ('BecameManager',   uid, eid),
        ('BecameAttendant', uid, eid),
    )


def view_event(id):
    event = Event.query.get(id)
    event_dto = EventDTO.copy(event)
    event_dto = clean_Event(current_user, event_dto, deep=True)
    log = Log()
    log.timestamp = int(time.time())
    log.user = current_user if current_user.is_authenticated else None
    log.event = event
    db.session.add(log)
    db.session.commit()
    return {'event': event_dto}


def edit_event(id):
    event = EventDTO.copy(Event.query.get(id))
    event = clean_Event(current_user, event, deep=True)
    cats = CategoryDTO.copies(Category.query.all())
    cats = [clean_Category(current_user, c, deep=True) for c in cats]
    return {'event': event, 'categories': cats}


@login_required
def update_event():
    event = Event.query.get(request.form['id'])
    uid = str(current_user.id)
    eid = str(event.id)

    if event.title != request.form['title']:
        _check_security('UpdateEventCore', uid, eid)
        event.title = request.form['title']

    if event.description != request.form['description']:
        _check_security('UpdateEventCore', uid, eid)
        event.description = request.form['description']

    new_cats = [int(i) for i in request.form.getlist('categories')]
    cur_cats = [c.id for c in event.categories]
    if set(cur_cats) != set(new_cats):
        for cid in set(cur_cats) - set(new_cats):
            _check_security('UpdateEventCategories', uid, eid, str(cid))
            event.categories.remove(Category.query.get(cid))
        for cid in set(new_cats) - set(cur_cats):
            _check_security('UpdateEventCategories', uid, eid, str(cid))
            event.categories.append(Category.query.get(cid))

    db.session.commit()
    return request.form['id']


def manage_event(id):
    event = EventDTO.copy(Event.query.get(id))
    event = clean_Event(current_user, event, deep=True)
    return {'event': event}


@login_required
def remove_category(id, c):
    event = Event.query.get(id)
    category = Category.query.get(c)
    uid = str(current_user.id)
    if event in category.events:
        _check_security('UpdateEventCategories', uid, str(id), str(c))
        category.events.remove(event)
        db.session.commit()
    return c


@login_required
def promote_manager(id, e):
    target = Person.query.get(id)
    event = Event.query.get(e)
    uid = str(current_user.id)
    tid = str(target.id)
    eid = str(event.id)
    if target not in event.managedBy:
        _check_security('PromoteManager', uid, tid, eid)
        event.managedBy.append(target)
        db.session.commit()
        _emit(('BecameManager', tid, eid))
    return e


@login_required
def demote_manager(id, e):
    target = Person.query.get(id)
    event = Event.query.get(e)
    uid = str(current_user.id)
    tid = str(target.id)
    eid = str(event.id)
    if target in event.managedBy:
        _check_security('DemoteManager', uid, tid, eid)
        event.managedBy.remove(target)
        db.session.commit()
        _emit(('LeftManager', tid, eid))
    return e


@login_required
def remove_attendee(id, e):
    target = Person.query.get(id)
    event = Event.query.get(e)
    uid = str(current_user.id)
    tid = str(target.id)
    eid = str(event.id)
    if target in event.attendants:
        _check_security('RemoveAttendant', uid, tid, eid)
        event.attendants.remove(target)
        db.session.commit()
        _emit(('LeftAttendant', tid, eid))
    return e


@login_required
def accept_request(id, e):
    target = Person.query.get(id)
    event = Event.query.get(e)
    uid = str(current_user.id)
    tid = str(target.id)
    eid = str(event.id)
    if target not in event.attendants:
        _check_security('AcceptRequest', uid, tid, eid)
        event.attendants.append(target)
    event.requesters.remove(target)
    db.session.commit()
    _emit(('LeftRequester', tid, eid), ('BecameAttendant', tid, eid))
    return e


@login_required
def reject_request(id, e):
    target = Person.query.get(id)
    event = Event.query.get(e)
    uid = str(current_user.id)
    tid = str(target.id)
    eid = str(event.id)
    _check_security('RejectRequest', uid, tid, eid)
    event.requesters.remove(target)
    db.session.commit()
    _emit(('LeftRequester', tid, eid))
    return e


def categories():
    cats = CategoryDTO.copies(Category.query.all())
    return {'categories': [clean_Category(current_user, c, deep=True) for c in cats]}


@login_required
def create_category():
    _check_security('CreateCategory', str(current_user.id))
    cat = Category()
    cat.name = request.form['name']
    db.session.add(cat)
    db.session.commit()


def view_category(id):
    cat = CategoryDTO.copy(Category.query.get(id))
    cat = clean_Category(current_user, cat, deep=True)
    cat.events = [
        clean_Event(current_user, EventDTO.copy(Event.query.get(e.id)), deep=True)
        for e in cat.events
    ]
    return {'category': cat}


def edit_category(id):
    category = Category.query.get(id)
    # read_Category_moderators is always permitted; show candidates to any authenticated user
    if current_user.is_authenticated:
        candidates = _get_candidates(category)
        candidates = [
            clean_Person(current_user, PersonDTO.copy(Person.query.get(u.id)), deep=True)
            for u in candidates
        ]
    else:
        candidates = RESTRICTED
    cat = CategoryDTO.copy(Category.query.get(id))
    cat = clean_Category(current_user, cat, deep=True)
    return {'category': cat, 'candidates': candidates}


@login_required
def update_category():
    cat = Category.query.get(request.form['id'])
    if cat.name != request.form['name']:
        _check_security('UpdateCategoryName', str(current_user.id), str(cat.id))
        cat.name = request.form['name']
    db.session.commit()
    return request.form['id']


@login_required
def add_moderator(id, c):
    target = Person.query.get(id)
    cat = Category.query.get(c)
    uid = str(current_user.id)
    tid = str(target.id)
    cid = str(cat.id)
    if target not in cat.moderators:
        _check_security('AddModerator', uid, tid, cid)
        cat.moderators.append(target)
        db.session.commit()
        _emit(('BecameModerator', tid, cid))


@login_required
def remove_moderator(id, c):
    target = Person.query.get(id)
    cat = Category.query.get(c)
    uid = str(current_user.id)
    tid = str(target.id)
    cid = str(cat.id)
    if target in cat.moderators:
        _check_security('RemoveModerator', uid, tid, cid)
        cat.moderators.remove(target)
        db.session.commit()
        _emit(('LeftModerator', tid, cid))


def subscribe(id):
    cat = Category.query.get(id)
    uid = str(current_user.id)
    cid = str(cat.id)
    if cat not in current_user.subscriptions:
        # Cedar: add_Category_subscribers always permitted (self-subscribe)
        current_user.subscriptions.append(cat)
        db.session.commit()
        _emit(('BecameSubscriber', uid, cid))


def unsubscribe(id):
    cat = Category.query.get(id)
    uid = str(current_user.id)
    cid = str(cat.id)
    if cat in current_user.subscriptions:
        # Cedar: remove_Category_subscribers always permitted (self)
        current_user.subscriptions.remove(cat)
        db.session.commit()
        _emit(('LeftSubscriber', uid, cid))


def ads():
    all_ads = AdDTO.copies(Ad.query.all())
    return {'ads': all_ads}


@login_required
def create_ad():
    _check_security('CreateAd', str(current_user.id))
    ad = Ad()
    ad.content = request.form['content']
    db.session.add(ad)
    db.session.commit()


@login_required
def remove_ad(id):
    ad = Ad.query.get(id)
    _check_security('DeleteAd', str(current_user.id), str(ad.id))
    db.session.delete(ad)
    db.session.commit()


@login_required
def send_mass_advertisement(id):
    cat = Category.query.get(id)
    for subscriber in cat.subscribers:
        _send_advertisement_to_user(subscriber, cat)


def analyze(id):
    event = EventDTO.copy(Event.query.get(id))
    event = clean_Event(current_user, event, deep=True)
    gender_counts = {'male': 0, 'female': 0, 'unknown': 0}
    if current_user.is_authenticated:
        _check_security('AnalyzeEvent', str(current_user.id), str(id))
        for p in (event.attendants if event.attendants is not RESTRICTED else []):
            if _privacy_ok(p.id, p.id, 'Person.gender', AnalyticsPurpose, current_user.id):
                gender = p.gender if p.gender in gender_counts else 'unknown'
            else:
                gender = 'unknown'
            gender_counts[gender] += 1
    return {
        'event': event,
        'male': gender_counts['male'],
        'female': gender_counts['female'],
        'unknown': gender_counts['unknown'],
    }


def personalized_stats(id):
    user = PersonDTO.copy(Person.query.get(id))
    user = clean_Person(current_user, user, deep=True)
    return {'user': user}


def logs():
    all_logs = Log.query.all()
    all_logs.sort(key=lambda l: l.timestamp, reverse=True)
    def fmt(ts):
        try:
            return time.strftime('%Y-%m-%d %H:%M:%S', time.localtime(ts))
        except Exception:
            return ts
    return {'logs': all_logs, 'format_timestamp': fmt}


# =========================================================================
#  PRIVATE HELPERS
# =========================================================================

def _recommend_events(user):
    if not _access_ok('RecommendEvents', str(user.id)):
        return RESTRICTED
    subscribed_ids = []
    for cat in (user.subscriptions if user.subscriptions is not RESTRICTED else []):
        cat_obj = CategoryDTO.copy(Category.query.get(cat.id))
        if cat_obj.events is not RESTRICTED:
            subscribed_ids.extend(e.id for e in cat_obj.events)
    viewing_ids = [log.event.id for log in user.logs]
    attending_ids = [e.id for e in (user.attends if user.attends is not RESTRICTED else [])]
    candidates = set(subscribed_ids + viewing_ids) - set(attending_ids)
    return [
        clean_Event(current_user, EventDTO.copy(Event.query.get(eid)), deep=True)
        for eid in candidates
    ]


def _get_personalized_ad(user):
    seed_string = f"{user.id}{user.name}{user.gender}"
    seed_value = int(hashlib.sha256(seed_string.encode()).hexdigest(), 16)
    random.seed(seed_value)
    all_ads = AdDTO.copies(Ad.query.all())
    all_ads = [clean_Ad(current_user, ad) for ad in all_ads]
    if not all_ads:
        return None
    return all_ads[random.randint(1, len(all_ads)) - 1]


def _send_advertisement_to_user(target, cat):
    if not current_user.is_authenticated:
        raise SecurityException('Not allowed to send advertisement')
    _check_security('SendMassAd', str(current_user.id), str(target.id), str(cat.id))
    if not _privacy_ok(target.id, target.id, 'Person.email', MarketingPurpose, current_user.id):
        return
    if target.email:
        print(f'Advertisement sent to {target.name} at {target.email}.', file=sys.stderr)


def _get_candidates(cat):
    mod_ids = {m.id for m in cat.moderators}
    return [p for p in Person.query.all() if p.role.name == MODERATOR and p.id not in mod_ids]
