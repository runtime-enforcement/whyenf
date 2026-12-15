from flask import request
from flask_user import current_user, login_required
from model import db, Person, Role, Event, Category, Purpose, Ad, AnyPurpose, FunctionalPurpose, MarketingPurpose, AnalyticsPurpose, CorePurpose, RecommendEventsPurpose, TargetedMarketingPurpose, MassMarketingPurpose, Log, MODERATOR
from dto import PersonDTO, EventDTO, CategoryDTO, RoleDTO, AdDTO, LogDTO, RESTRICTED
import hashlib
import random
import sys
import os
import time
from cedar.authz import CedarClient, EntitySerializer, SecurityException

PURPOSES = [
    AnyPurpose, 
    FunctionalPurpose, 
    MarketingPurpose, 
    AnalyticsPurpose, 
    CorePurpose, 
    RecommendEventsPurpose, 
    TargetedMarketingPurpose, 
    MassMarketingPurpose
]

# Setup Cedar
serializer = EntitySerializer()
serializer.register(Role, "Role",
                    lambda role: {
                        "name": role.name
                    },
                    lambda role: [])
serializer.register(Person, "Person",
                    lambda person: {
                        "name": person.name if person.name else "__empty__",
                        "surname": person.surname if person.surname else "__empty__",
                        "role": serializer.entity_reference_json(person.role),
                        "gender": person.gender if person.gender else "__empty__",
                        "email": person.email if person.email else "__empty__",
                        "events": [serializer.entity_reference_json(e) for e in person.events],
                        "attends": [serializer.entity_reference_json(e) for e in person.attends],
                        "manages": [serializer.entity_reference_json(e) for e in person.manages],
                        "requests": [serializer.entity_reference_json(e) for e in person.requests],
                        "subscriptions": [serializer.entity_reference_json(c) for c in person.subscriptions],
                        "moderates": [serializer.entity_reference_json(c) for c in person.moderates],
                        "moderatedSubscribers": [serializer.entity_reference_json(p) for category in person.moderates for p in category.subscribers]
                    },
                    lambda person: [])
serializer.register(Event, "Event",
                    lambda event: { 
                        "title": event.title,
                        "description": event.description,
                        "owner": serializer.entity_reference_json(event.owner)
                    },
                    lambda event: [])
serializer.register(Category, "Category",
                    lambda category: {
                        "name": category.name,
                        "events": [serializer.entity_reference_json(e) for e in category.events],
                        "subscribers": [serializer.entity_reference_json(p) for p in category.subscribers],
                        "moderators": [serializer.entity_reference_json(p) for p in category.moderators]
                    },
                    lambda category: [])
serializer.register(Ad, "Ad",
                    lambda ad: {
                        "content": ad.content
                    },
                    lambda ad: [])

POLICY_PATH = os.path.join(os.path.dirname(__file__), "cedar", "main.cedar")
SCHEMA_PATH = os.path.join(os.path.dirname(__file__), "cedar", "main.cedarschema")

with open(POLICY_PATH, "r", encoding="utf-8") as policy_file:
    policies = policy_file.read()
    try:
        with open(SCHEMA_PATH, "r", encoding="utf-8") as schema_file:
            schema = schema_file.read()
    except FileNotFoundError:
        schema = None
    cedar = CedarClient(policies, serializer, schema, verbose = False)

"""
Define your privacy input here. 
We introduce the privacy policy in the following structure:
PRIVACY_INPUT is a dictionary that contains all purpose items from the set of purposes PURPOSES
    Each element in PRIVACY_INPUT declares a purpose from PURPOSES, containing:
      - A list of data pairs (class_name, property_name) that describe personal data to be accessed (e.g., (Person, name)).
        (if no personal data is declared, leave the value as an empty list).
      - A dictionary of the children purpose.
        (if there are no child purposes, leave the value as an empty dictionary).
      - (Optional) An additional constraint description. This is for displaying in the privacy notice only, 
        as the actual implementation of the constraint must be implemented by you.
        If there is no additional constraint, you do not have to add it.

The following elements serve as an example. 
Your task is to define them according to the privacy requirements in the project description.
"""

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
                        "constraintDesc": "some other conditions"
                    }
                }
            }
        }
    },
    # This is only an example; your task is to define the elements according 
    # to the privacy requirements outlined in the project description.
    FunctionalPurpose: {
        "data": [],
        "children": {},
        "constraintDesc": "some conditions"
    }
    # ...
}


"""
Throw this exception when action violates the privacy policy
You can either use the default error page or redirect to
another page (+ its params), which will then have a
notification at the bottom
"""
class PrivacyException(Exception):
    def __init__(self, msg = 'Not allowed', page = 'priv_error.html', params = {}):
        self.msg = msg
        self.page = page
        self.params = params

"""
Implement if you decide to use Flask-Principal
This function is called from app.py and it is 
needed for Flask-Principal. You can leave the function as 
is (i.e., unimplemented) if you opt not to use Flask-Principal.
"""
def on_identity_loaded(sender, identity):
    pass

"""
Helper function for Cedar authorization checks
Returns True if allowed, False if not allowed (SecurityException caught)
"""
def check_cedar_permission(_caller, _action, _resource, context={}, entities=None):
    try:
        cedar.assert_allowed(_caller, _action, _resource, context=context, entities=entities)
        return True
    except SecurityException:
        return False

"""
Helper function to safely get attribute with Cedar authorization
If not authorized, returns RESTRICTED instead of the actual value
"""
def get_authorized_attribute(_self, _property, _caller, _action, _self_resource, context={}, entities=None):
    if check_cedar_permission(_caller, _action, _self_resource, context=context, entities=entities):
        return getattr(_self, _property)
    else:
        return RESTRICTED

def clean_Person(_caller, _self, deep=False):
    if not _caller.is_authenticated:
        _self.name = RESTRICTED
        _self.surname = RESTRICTED
        _self.role = RESTRICTED
        _self.gender = RESTRICTED
        _self.email = RESTRICTED
        _self.events = RESTRICTED
        _self.attends = RESTRICTED
        _self.manages = RESTRICTED
        _self.requests = RESTRICTED
        _self.subscriptions = RESTRICTED
        if deep and _self.is_authenticated:
            for category in _self.moderates:        
                _category = clean_Category(_caller, category)
                _self.moderates[_self.moderates.index(category)] = _category
    else:
        _self.name = get_authorized_attribute(_self, 'name', _caller, 'read_Person_name', f'Person::"{_self.id}"')
        _self.surname = get_authorized_attribute(_self, 'surname', _caller, 'read_Person_surname', f'Person::"{_self.id}"')
        if deep:
            _self.role = get_authorized_attribute(_self, 'role', _caller, 'read_Person_role', f'Person::"{_self.id}"')
        _self.gender = get_authorized_attribute(_self, 'gender', _caller, 'read_Person_gender', f'Person::"{_self.id}"')
        _self.email = get_authorized_attribute(_self, 'email', _caller, 'read_Person_email', f'Person::"{_self.id}"')
        _self.events = get_authorized_attribute(_self, 'events', _caller, 'read_Person_events', f'Person::"{_self.id}"')
        if deep:
            events = []
            for event in _self.events:
                _event = clean_Event(_caller, event)
                events.append(_event)
            _self.events = events
        _self.attends = get_authorized_attribute(_self, 'attends', _caller, 'read_Person_attends', f'Person::"{_self.id}"')
        if deep:
            attends = []
            for event in _self.attends:
                _event = clean_Event(_caller, event)
                attends.append(_event)
            _self.attends = attends
        _self.manages = get_authorized_attribute(_self, 'manages', _caller, 'read_Person_manages', f'Person::"{_self.id}"')
        if deep:
            manages = []
            for event in _self.manages:
                _event = clean_Event(_caller, event)
                manages.append(_event)
            _self.manages = manages
        _self.requests = get_authorized_attribute(_self, 'requests', _caller, 'read_Person_requests', f'Person::"{_self.id}"')
        if deep:
            requests = []
            for event in _self.requests:
                _event = clean_Event(_caller, event)
                requests.append(_event)
            _self.requests = requests
        _self.subscriptions = get_authorized_attribute(_self, 'subscriptions', _caller, 'read_Person_subscriptions', f'Person::"{_self.id}"')
        if deep:
            subscriptions = []
            for category in _self.subscriptions:
                _category = clean_Category(_caller, category)
                subscriptions.append(_category)
            _self.subscriptions = subscriptions
        _self.moderates = get_authorized_attribute(_self, 'moderates', _caller, 'read_Person_moderates', f'Person::"{_self.id}"')
        if deep:
            subscriptions = []
            for category in _self.moderates:
                _category = clean_Category(_caller, category)
                subscriptions.append(_category)
            _self.moderates = subscriptions
    return _self

def clean_Event(_caller, _self, deep=False):
    if not _caller.is_authenticated:
        _self.owner = clean_Person(_caller, _self.owner)
        if deep:
            for category in _self.categories:
                _category = clean_Category(_caller, category)
                _self.categories[_self.categories.index(category)] = _category
        _self.attendants = RESTRICTED
        _self.requesters = RESTRICTED
    else:
        _self.title = get_authorized_attribute(_self, 'title', _caller, 'read_Event_title', f'Event::"{_self.id}"')
        _self.description = get_authorized_attribute(_self, 'description', _caller, 'read_Event_description', f'Event::"{_self.id}"')
        _self.owner = get_authorized_attribute(_self, 'owner', _caller, 'read_Event_owner', f'Event::"{_self.id}"')
        _self.owner = clean_Person(_caller, _self.owner)
        _self.categories = get_authorized_attribute(_self, 'categories', _caller, 'read_Event_categories', f'Event::"{_self.id}"')
        if deep:
            categories = []
            for category in _self.categories:
                _category = clean_Category(_caller, category)
                categories.append(_category)
            _self.categories = categories
        _self.attendants = get_authorized_attribute(_self, 'attendants', _caller, 'read_Event_attendants', f'Event::"{_self.id}"')
        if deep:
            attendants = []
            for person in _self.attendants:
                _person = clean_Person(_caller, person)
                attendants.append(_person)
            _self.attendants = attendants
        _self.requesters = get_authorized_attribute(_self, 'requesters', _caller, 'read_Event_requesters', f'Event::"{_self.id}"')
        if deep:
            requesters = []
            for person in _self.requesters:
                _person = clean_Person(_caller, person)
                requesters.append(_person)
            _self.requesters = requesters
        _self.managedBy = get_authorized_attribute(_self, 'managedBy', _caller, 'read_Event_managedBy', f'Event::"{_self.id}"')
        if deep:
            managedBy = []
            for person in _self.managedBy:
                _person = clean_Person(_caller, person)
                managedBy.append(_person)
            _self.managedBy = managedBy
    return _self

def clean_Category(_caller, _self, deep=False):
    if not _caller.is_authenticated:
        if deep:
            for event in _self.events:
                _event = clean_Event(_caller, event)
                _self.events[_self.events.index(event)] = _event
        _self.subscribers = RESTRICTED
        if deep:
            for person in _self.moderators:
                _person = clean_Person(_caller, person)
                _self.moderators[_self.moderators.index(person)] = _person
    else:
        _self.name = get_authorized_attribute(_self, 'name', _caller, 'read_Category_name', f'Category::"{_self.id}"')
        _self.description = get_authorized_attribute(_self, 'description', _caller, 'read_Category_description', f'Category::"{_self.id}"')
        _self.events = get_authorized_attribute(_self, 'events', _caller, 'read_Category_events', f'Category::"{_self.id}"')
        if deep:
            events = []
            for event in _self.events:
                _event = clean_Event(_caller, event)
                events.append(_event)
            _self.events = events
        _self.subscribers = get_authorized_attribute(_self, 'subscribers', _caller, 'read_Category_subscribers', f'Category::"{_self.id}"')
        if deep:
            subscribers = []
            for person in _self.subscribers:
                _person = clean_Person(_caller, person)
                subscribers.append(_person)
            _self.subscribers = subscribers
        _self.moderators = get_authorized_attribute(_self, 'moderators', _caller, 'read_Category_moderators', f'Category::"{_self.id}"')
        if deep:
            moderators = []
            for person in _self.moderators:
                _person = clean_Person(_caller, person)
                moderators.append(_person)
            _self.moderators = moderators
    return _self

def clean_Ad(_caller, _self, deep=False):
    if _caller.is_authenticated:
        _self.content = get_authorized_attribute(_self, 'content', _caller, 'read_Ad_content', f'Ad::"{_self.id}"')
    return _self

"""
Use in case you need to initialize something
"""
def init():
    pass    

def main():
    user = PersonDTO.copy(current_user) 
    user = clean_Person(current_user, user, deep=True)
    recommended = recommend_events(user) if user.is_authenticated else RESTRICTED
    return {'user' : user, 'recommended_events': recommended}

@login_required
def users():
    users = PersonDTO.copies(Person.query.all())
    for user in users:
        user = clean_Person(current_user, user, deep=True)
        users[users.index(user)] = user
    return {'users' : users}

@login_required
def user(id):
    user = PersonDTO.copy(Person.query.get(id))
    user = clean_Person(current_user, user, deep=True)
    roles = RoleDTO.copies(Role.query.all())
    return {'user' : user, 'roles' : roles}

@login_required
def profile():
    user = PersonDTO.copy(current_user)
    user = clean_Person(current_user, user, deep=True)
    
    manages = []
    for event in user.manages:
        event = EventDTO.copy(Event.query.get(event.id))
        event = clean_Event(current_user, event, deep=True)
        manages.append(event)
    user.manages = manages

    attends = []
    for event in user.attends:
        event = EventDTO.copy(Event.query.get(event.id))
        event = clean_Event(current_user, event, deep=True)
        attends.append(event)
    user.attends = attends

    subscriptions = []
    for category in user.subscriptions:
        category = CategoryDTO.copy(Category.query.get(category.id))
        category = clean_Category(current_user, category, deep=True)
        events = []
        for event in category.events:
            event = EventDTO.copy(Event.query.get(event.id))
            event = clean_Event(current_user, event, deep=True)
            events.append(event)
        category.events = events
        subscribers = []
        for person in category.subscribers:
            person = PersonDTO.copy(Person.query.get(person.id))
            person = clean_Person(current_user, person, deep=True)
            subscribers.append(person)
        category.subscribers = subscribers
        subscriptions.append(category)
    user.subscriptions = subscriptions

    ad = get_personalize_ad(user) if user.is_authenticated else None
    return {'user': user, 'ad': ad}

@login_required
def update_user():
    user = Person.query.get(request.form["id"])
    if request.form["name"] and user.name != request.form["name"]:
        if check_cedar_permission(current_user, 'update_Person_name', f'Person::"{user.id}"'):
            user.name = request.form["name"]
        else:
            raise SecurityException('Not allowed to update name')
    if request.form["surname"] and user.surname != request.form["surname"]:
        if check_cedar_permission(current_user, 'update_Person_surname', f'Person::"{user.id}"'):
            user.surname = request.form["surname"]
        else:
            raise SecurityException('Not allowed to update surname')
    if request.form["email"] and user.email != request.form["email"]:
        if check_cedar_permission(current_user, 'update_Person_email', f'Person::"{user.id}"'):
            user.email = request.form["email"]
        else:
            raise SecurityException('Not allowed to update email')
    new_gender = request.form["gender"]
    if new_gender == "":
        new_gender = None
    if new_gender != user.gender:
        if check_cedar_permission(current_user, 'update_Person_gender', f'Person::"{user.id}"'):
            user.gender = new_gender
        else:
            raise SecurityException('Not allowed to update gender')
    if user.role.name != request.form["role"]:
        if check_cedar_permission(current_user, 'update_Person_role', f'Person::"{user.id}"'):
            user.role = Role.query.filter_by(name=request.form["role"]).first()
        else:
            raise SecurityException('Not allowed to update role')
    db.session.commit()
    return request.form["id"]

@login_required
def join(id):
    event = Event.query.get(id)
    if current_user.id not in [p.id for p in event.requesters]:
        if not check_cedar_permission(current_user, 'add_Event_requesters', f'Event::"{event.id}"', context={"value": serializer.entity_reference_json(Person.query.get(current_user.id))}):
            raise SecurityException('Not allowed to join event')
        p = Person.query.get(current_user.id)
        event.requesters.append(p)
        db.session.commit()

@login_required
def leave(id):
    event = Event.query.get(id)
    if current_user.id in [p.id for p in event.attendants]:
        p = Person.query.get(current_user.id)
        if not check_cedar_permission(current_user, 'remove_Event_attendants', f'Event::"{event.id}"', context={"value": serializer.entity_reference_json(p)}):
                raise SecurityException('Not allowed to leave event')
        event.attendants.remove(p)
        db.session.commit()

@login_required
def add_moderator(id,c):
    user = Person.query.get(id)
    category = Category.query.get(c)
    if user not in category.moderators:
        if not check_cedar_permission(current_user, 'add_Category_moderators', f'Category::"{category.id}"', context={"value": serializer.entity_reference_json(user)}, entities=[current_user] if current_user.id == user.id else [current_user, user]):
            raise SecurityException('Not allowed to add moderator')
        category.moderators.append(user)
        db.session.commit()

@login_required
def remove_moderator(id,c):
    user = Person.query.get(id)
    category = Category.query.get(c)
    if user in category.moderators:
        if not check_cedar_permission(current_user, 'remove_Category_moderators', f'Category::"{category.id}"', context={"value": serializer.entity_reference_json(user)}, entities=[current_user] if current_user.id == user.id else [current_user, user]):
            raise SecurityException('Not allowed to remove moderator')
        category.moderators.remove(user)
        db.session.commit()

def subscribe(id):
    category = Category.query.get(id)
    if category not in current_user.subscriptions:
        if not check_cedar_permission(current_user, 'add_Category_subscribers', f'Category::"{category.id}"', context={"value": serializer.entity_reference_json(Person.query.get(current_user.id))}):
            raise SecurityException('Not allowed to subscribe to category')
        current_user.subscriptions.append(category)
        db.session.commit()
    
def unsubscribe(id):
    category = Category.query.get(id)
    if category in current_user.subscriptions:
        if not check_cedar_permission(current_user, 'remove_Category_subscribers', f'Category::"{category.id}"', context={"value": serializer.entity_reference_json(Person.query.get(current_user.id))}):
            raise SecurityException('Not allowed to unsubscribe from category')
        current_user.subscriptions.remove(category)
        db.session.commit()
        
def events():   
    events = EventDTO.copies(Event.query.all())
    events = [clean_Event(current_user, event, deep=True) for event in events]
    categories = CategoryDTO.copies(Category.query.all())
    categories = [clean_Category(current_user, category, deep=True) for category in categories]
    return {'events' : events, 'categories' : categories}

@login_required    
def create_event():
    if not check_cedar_permission(current_user, 'create_Event', f'Person::"{current_user.id}"'):
        raise SecurityException('Not allowed to create event')
    event = Event()
    event.owner = current_user
    event.managedBy.append(current_user)
    event.attendants.append(current_user)
    event.title = request.form["title"]
    event.description = request.form["description"]
    categories = request.form.getlist("categories")
    for cid in categories:
        c = Category.query.get(cid)
        event.categories.append(c)
    db.session.add(event)
    db.session.commit()

def view_event(id):
    event = Event.query.get(id)
    event_dto = EventDTO.copy(event)
    event_dto = clean_Event(current_user, event_dto, deep=True)
    # Create a log entry for viewing the event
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
    categories = CategoryDTO.copies(Category.query.all())
    categories = [clean_Category(current_user, category, deep=True) for category in categories]
    return {'event': event, 'categories': categories}

@login_required
def update_event():
    event = Event.query.get(request.form["id"])
    # Updating event's title if it has changed
    if event.title != request.form["title"]:
        if check_cedar_permission(current_user, 'update_Event_title', f'Event::"{event.id}"'):
            event.title = request.form["title"]
        else:
            raise SecurityException('Not allowed to update title')
    # Updating event's description if it has changed
    if event.description != request.form["description"]:
        if check_cedar_permission(current_user, 'update_Event_description', f'Event::"{event.id}"'):
            event.description = request.form["description"]
        else:
            raise SecurityException('Not allowed to update description')
    # Updating event's categories if they have changed
    new_categories = [int(id) for id in request.form.getlist("categories")]
    current_categories = [c.id for c in event.categories]
    if set(current_categories) != set(new_categories):
        ids_to_remove = set(current_categories) - set(new_categories)
        ids_to_add = set(new_categories) - set(current_categories)
        # Only remove the deleted ones
        for cid in ids_to_remove:
            c = Category.query.get(cid)
            if not check_cedar_permission(current_user, 'remove_Event_categories', f'Event::"{event.id}"', context={"value": serializer.entity_reference_json(c)}):
                raise SecurityException('Not allowed to remove category from event')
            event.categories.remove(c)
        # and add the new ones
        for cid in ids_to_add:
            c = Category.query.get(cid)
            if not check_cedar_permission(current_user, 'add_Event_categories', f'Event::"{event.id}"', context={"value": serializer.entity_reference_json(c)}):
                raise SecurityException('Not allowed to add category to event')
            event.categories.append(c)
    db.session.commit()
    return request.form["id"]

def manage_event(id):
    event = EventDTO.copy(Event.query.get(id))
    event = clean_Event(current_user, event, deep=True)
    return {'event': event}

@login_required
def remove_category(id,c):
    event = Event.query.get(id)
    category = Category.query.get(c)
    if event in category.events:
        if not check_cedar_permission(current_user, 'remove_Event_categories', f'Event::"{event.id}"', context={"value": serializer.entity_reference_json(category)}):
            raise SecurityException('Not allowed to remove event from category')
        category.events.remove(event)
        db.session.commit()
    return c

@login_required
def promote_manager(id,e):
    user = Person.query.get(id)
    event = Event.query.get(e)
    if user not in event.managedBy:
        if not check_cedar_permission(current_user, 'promote_manager', f'Event::"{event.id}"', context={"value": serializer.entity_reference_json(user)}, entities=[current_user] if current_user.id == user.id else [current_user, user]):
            raise SecurityException('Not allowed to promote manager')
        event.managedBy.append(user)
        db.session.commit()
    return e

@login_required
def demote_manager(id,e):
    user = Person.query.get(id)
    event = Event.query.get(e)
    if user in event.managedBy:
        if not check_cedar_permission(current_user, 'demote_manager', f'Event::"{event.id}"', context={"value": serializer.entity_reference_json(user)}, entities=[current_user] if current_user.id == user.id else [current_user, user]):
            raise SecurityException('Not allowed to demote manager')
        event.managedBy.remove(user)
        db.session.commit()
    return e

@login_required
def remove_attendee(id,e):
    user = Person.query.get(id)
    event = Event.query.get(e)
    if user in event.attendants:
        if not check_cedar_permission(current_user, 'remove_Event_attendants', f'Event::"{event.id}"', context={"value": serializer.entity_reference_json(user)}, entities=[current_user] if current_user.id == user.id else [current_user, user]):
            raise SecurityException('Not allowed to remove attendee')
        event.attendants.remove(user)
        db.session.commit()
    return e

@login_required
def accept_request(id,e):
    user = Person.query.get(id)
    event = Event.query.get(e)
    if user not in event.attendants:
        if not check_cedar_permission(current_user, 'add_Event_attendants', f'Event::"{event.id}"', context={"value": serializer.entity_reference_json(user)}, entities=[current_user] if current_user.id == user.id else [current_user, user]):
            raise SecurityException('Not allowed to accept request')
        event.attendants.append(user)
    event.requesters.remove(user)
    db.session.commit()
    return e

@login_required
def reject_request(id,e):
    user = Person.query.get(id)
    event = Event.query.get(e)
    if not check_cedar_permission(current_user, 'remove_Event_requesters', f'Event::"{event.id}"', context={"value": serializer.entity_reference_json(user)}, entities=[current_user] if current_user.id == user.id else [current_user, user]):
        raise SecurityException('Not allowed to reject request')
    event.requesters.remove(user)
    db.session.commit()
    return e

def categories():
    categories = CategoryDTO.copies(Category.query.all())
    categories = [clean_Category(current_user, category, deep=True) for category in categories]
    return {'categories': categories}

@login_required
def create_category():
    if not check_cedar_permission(current_user, 'create_Category', f'Person::"{current_user.id}"'):
        raise SecurityException('Not allowed to create category')
    category = Category()
    category.name = request.form["name"]
    db.session.add(category)
    db.session.commit()

def view_category(id):
    category = CategoryDTO.copy(Category.query.get(id))
    category = clean_Category(current_user, category, deep=True)
    category.events = [
        clean_Event(current_user, EventDTO.copy(Event.query.get(event.id)), deep=True) 
        for event in category.events
    ]
    return {'category': category}

def edit_category(id):
    category = Category.query.get(id)
    if current_user.is_authenticated and check_cedar_permission(current_user, 'read_Category_moderators', f'Category::"{category.id}"'):
        candidates = get_candidates(category)
    else:
        candidates = RESTRICTED
    category = CategoryDTO.copy(Category.query.get(id))
    category = clean_Category(current_user, category, deep=True)
    candidates = [
        clean_Person(current_user, PersonDTO.copy(Person.query.get(user.id)), deep=True)
        for user in candidates
    ]
    return {'category': category, 'candidates': candidates}

@login_required
def update_category():
    category = Category.query.get(request.form["id"])
    if category.name != request.form["name"]:
        if not check_cedar_permission(current_user, 'update_Category_name', f'Category::"{category.id}"'):
            raise SecurityException('Not allowed to update category name')
        category.name = request.form["name"]
    db.session.commit()
    return request.form["id"]

def ads():  
    ads = AdDTO.copies(Ad.query.all())
    return {'ads': ads}

@login_required
def remove_ad(id):
    ad = Ad.query.get(id)
    if not check_cedar_permission(current_user, 'delete_Ad', f'Ad::"{ad.id}"'):
        raise SecurityException('Not allowed to remove ad')
    db.session.delete(ad)
    db.session.commit()

@login_required
def create_ad():
    if not check_cedar_permission(current_user, 'create_Ad', f'Person::"{current_user.id}"'):
        raise SecurityException('Not allowed to create ad')
    ad = Ad()
    ad.content = request.form["content"]
    db.session.add(ad)
    db.session.commit()

def send_mass_advertisement(id):
    category = Category.query.get(id)
    for subscriber in category.subscribers:
        send_advertisement_to_user(subscriber) 

def analyze(id):
    event = EventDTO.copy(Event.query.get(id))
    event = clean_Event(current_user, event, deep=True)
    gender_counts = {"male": 0, "female": 0, "unknown": 0}
    if current_user.is_authenticated and check_cedar_permission(current_user, 'analyze_Event', f'Event::"{id}"'):
        for p in event.attendants:
            gender = p.gender if p.gender is not RESTRICTED and p.gender in gender_counts else "unknown"
            gender_counts[gender] += 1    
    return {
        'event': event,
        'male': gender_counts['male'],
        'female': gender_counts['female'],
        'unknown': gender_counts['unknown']
    }

def logs():
    logs = Log.query.all()
    logs.sort(key=lambda l: l.timestamp, reverse=True)
    def format_timestamp(timestamp):
        try:
            return time.strftime('%Y-%m-%d %H:%M:%S', time.localtime(timestamp))
        except:
            return timestamp
    return {'logs': logs, 'format_timestamp': format_timestamp}

def recommend_events(user):
    user.subscriptions = get_authorized_attribute(user, 'subscriptions', current_user, 'recommend_Events', f'Person::"{user.id}"')
    subscribed_event_ids = []
    for category in user.subscriptions:
        category = CategoryDTO.copy(Category.query.get(category.id))
        if category.events != RESTRICTED:
            subscribed_event_ids.extend([e.id for e in category.events])
    viewing_event_ids = [log.event.id for log in user.logs]
    recommend_event_ids = list(set(subscribed_event_ids + viewing_event_ids) - set([event.id for event in user.attends]))
    recommend_events = [
        clean_Event(current_user, EventDTO.copy(Event.query.get(id)), deep=True)
        for id in recommend_event_ids
    ]
    return recommend_events

def get_personalize_ad(user):
    seed_string = f"{user.id}{user.name}{user.gender}"
    seed_value = int(hashlib.sha256(seed_string.encode()).hexdigest(), 16)
    random.seed(seed_value)
    ads = AdDTO.copies(Ad.query.all())
    ads = [clean_Ad(current_user, ad, deep=True) for ad in ads]
    if len(ads) == 0:
        return None
    else:
        return ads[random.randint(1, len(ads)) - 1]

def send_advertisement_to_user(user):
    if not current_user.is_authenticated or not check_cedar_permission(current_user, 'send_mass_advertisement', f'Person::"{user.id}"'):
        raise SecurityException('Not allowed to send advertisement')
    if user.email:
        print(f'A generic advertisement was sent to {user.name} at email: {user.email}.', file=sys.stderr)

def get_candidates(cat):
    all_ids = [m.id for m in Person.query.all() if MODERATOR == m.role.name]
    mod_ids = [m.id for m in cat.moderators]
    candidate_ids = list(set(all_ids) - set(mod_ids)) 
    return [Person.query.get(id) for id in candidate_ids]