// Users can create events. 
permit (
    principal is Person,
    action == Action::"create_Event",
    resource is Person
);

// Everyone can read an event’s core information (title, description, and owner) 
// and any event’s categories. 
permit (
    principal is Person,
    action in [
        Action::"read_Event_title",
        Action::"read_Event_description",
        Action::"read_Event_owner",
        Action::"read_Event_categories"
    ],
    resource is Event
);


// Only an event’s managers can edit the event’s core information 
// with the exception of the owner association end, 
// which cannot be changed after it has been initially set 
// (Hint: you can determine whether the owner has been set by checking if it is null). 
permit (
    principal is Person,
    action in [
        Action::"update_Event_title",
        Action::"update_Event_description"
    ],
    resource is Event
) when {
    resource in principal.manages
};

// The event’s managers can edit (i.e., add and remove) event’s categories.
permit (
    principal is Person,
    action in [
        Action::"add_Event_categories",
        Action::"remove_Event_categories"
    ],
    resource is Event
) when {
    resource in principal.manages || context.value in principal.moderates
};

// Any user can see who is attending and who is managing an event. 
permit (
    principal is Person,
    action in [
        Action::"read_Event_attendants",
        Action::"read_Event_managedBy"
    ],
    resource is Event
);

// Only the owner can promote attendants to managers 
// (i.e., have them be the event’s managers in addition to attendants) 
permit (
    principal is Person,
    action == Action::"promote_manager",
    resource is Event
) when {
    resource in principal.events && resource in context.value.attends
};

// and demote managers to attendants. 
permit (
    principal is Person,
    action == Action::"demote_manager",
    resource is Event
) when {
    resource in principal.events && resource in context.value.manages && principal != context.value
};

// Managers can remove attendants from the event, 
// but only if the attendant is not a manager. 
permit (
    principal is Person,
    action == Action::"remove_Event_attendants",
    resource is Event
) when {
    resource in principal.manages && resource in context.value.attends 
    && (! (resource in context.value.manages))
};

// They can also add those who have requested to join an event as attendants. 
permit (
    principal is Person,
    action == Action::"add_Event_attendants",
    resource is Event
) when {
    resource in principal.manages && resource in context.value.requests
};

// Any user, except the event managers, can remove themselves 
// from attending the event. 
permit (
    principal is Person,
    action == Action::"remove_Event_attendants",
    resource is Event
) when {
    context.value == principal && resource in context.value.attends 
    && (! (resource in context.value.manages))
};

// The owner, however, cannot remove themselves from managing the event. 

// Any user can request to join an event and cancel their requests. 
permit (
    principal is Person,
    action == Action::"add_Event_requesters",
    resource is Event
) when {
    context.value == principal
};

permit (
    principal is Person,
    action == Action::"remove_Event_requesters",
    resource is Event
) when {
    context.value == principal && resource in principal.requests
};

// Only event managers can accept or deny requests. 
permit (
    principal is Person,
    action == Action::"remove_Event_requesters",
    resource is Event
) when {
    resource in principal.manages && resource in context.value.requests
};

// Managers can view all requests for the events they manage.
permit (
    principal is Person,
    action == Action::"read_Event_requesters",
    resource is Event
) when {
    resource in principal.manages
};

// Users can view any user’s core information (name, surname, and role). 
permit (
    principal is Person,
    action in [
        Action::"read_Person_name",
        Action::"read_Person_surname",
        Action::"read_Person_role"
    ],
    resource is Person
);

// Users can edit their own core information, except for their role. 
permit (
    principal is Person,
    action in [
        Action::"update_Person_name",
        Action::"update_Person_surname"
    ],
    resource is Person
) when {
    principal == resource
};

// They can view their own gender and email. 
permit (
    principal is Person,
    action in [
        Action::"read_Person_gender",
        Action::"read_Person_email"
    ],
    resource is Person
) when {
    principal == resource
};

// Each user can see the events they own, manage, attend, or 
// have requested access to, as well as the categories they are subscribed to. 
permit (
    principal is Person,
    action in [
        Action::"read_Person_events",
        Action::"read_Person_manages",
        Action::"read_Person_attends",
        Action::"read_Person_requests",
        Action::"read_Person_subscriptions"
    ],
    resource is Person
) when {
    principal == resource
};

// The categories moderated by a user are visible to everyone.
permit (
    principal is Person,
    action == Action::"read_Person_moderates",
    resource is Person
);

// Everyone can see who moderates a category. 
permit (
    principal is Person,
    action == Action::"read_Category_moderators",
    resource is Category
);

// Users can remove themselves from being a moderator of a category. 
permit (
    principal is Person,
    action == Action::"remove_Category_moderators",
    resource is Category
) when {
    principal == context.value
};

// Categories, their name, events, and moderators, are visible to everyone, 
permit (
    principal is Person,
    action in [
        Action::"read_Category_name",
        Action::"read_Category_events",
        Action::"read_Category_moderators"
    ],
    resource is Category
);

// but only category moderators can view the list of its subscribers. 
permit (
    principal is Person,
    action == Action::"read_Category_subscribers",
    resource is Category
) when {
    resource in principal.moderates
};

// Additionally, users can subscribe to and unsubscribe from categories.
permit (
    principal is Person,
    action == Action::"add_Category_subscribers",
    resource is Category
) when {
    context.value == principal
};

permit (
    principal is Person,
    action == Action::"remove_Category_subscribers",
    resource is Category
) when {
    context.value == principal && resource in principal.subscriptions
};

// Everyone can see the content of any Ad 
permit (
    principal is Person,
    action == Action::"read_Ad_content",
    resource is Ad
);

// but only the administrators can create, update the content, and delete an Ad.
permit (
    principal is Person,
    action == Action::"create_Ad",
    resource is Person
) when {
    principal.role == Role::"3"
};

permit (
    principal is Person,
    action in [
        Action::"update_Ad_content",
        Action::"delete_Ad"
    ],
    resource is Ad
) when {
    principal.role == Role::"3"
};

// Visitors can perform any actions allowed to everyone.

// Regular users can perform any actions allowed to Event Platform’s authenticated users.

// Moderators have all the permissions of regular users. 

// Additionally, they can remove events from the category they moderate. 
permit (
    principal is Person,
    action == Action::"remove_Event_categories",
    resource is Event
) when {
    context.value in principal.moderates
};

// They can also read the email of the subscribers of the category 
// they moderate.
permit (
    principal is Person, 
    action == Action::"read_Person_email",
    resource is Person
) when {
    resource in principal.moderatedSubscribers
};

// Administrators have the same permissions as regular users. 

// Additionally, administrators can read any user’s core information, gender, 
permit (
    principal is Person,
    action in [
        Action::"read_Person_name",
        Action::"read_Person_surname",
        Action::"read_Person_role",
        Action::"read_Person_gender"
    ],
    resource is Person
) when {
    principal.role == Role::"3"
};

// and edit any user’s role. 
permit (
    principal is Person,
    action == Action::"update_Person_role",
    resource is Person
) when {
    principal.role == Role::"3"
};

// They also manage moderators and categories: they can create 
permit (
    principal is Person,
    action == Action::"create_Category",
    resource is Person
) when {
    principal.role == Role::"3"
};

// and delete categories, 
// edit category names, 
permit (
    principal is Person,
    action in [
        Action::"delete_Category",
        Action::"update_Category_name"
    ],
    resource is Category
) when {
    principal.role == Role::"3"
};

// and add or remove users with the MODERATOR role as moderators of categories.
permit (
    principal is Person,
    action in [
        Action::"add_Category_moderators",
        Action::"remove_Category_moderators"
    ],
    resource is Category
) when {
    principal.role == Role::"3" && context.value.role == Role::"2"
};

// Analytics: This focuses on analyzing users’ data to generate insights and statistics. 
// Specifically, an administrator can analyze users attending an event.
permit(
    principal is Person,
    action == Action::"analyze_Event",
    resource is Event
) when {
    principal.role == Role::"3"
};

// your subscriptions for RecommendEvents Purpose, if you are a Regular user.
permit(
    principal is Person,
    action == Action::"recommend_Events",
    resource is Person
) when {
    principal == resource && principal.role == Role::"1"
};

permit(
    principal is Person,
    action == Action::"send_mass_advertisement",
    resource is Person
) when {
    resource in principal.moderatedSubscribers
};