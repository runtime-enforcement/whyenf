# ── Structural access-control events (suppressable) ──────────────────────────
ReadPersonEmail(reader: string, owner: string)-
ReadPersonGender(reader: string, owner: string)-
ReadPersonOwnData(reader: string, owner: string)-
ReadCategorySubscribers(reader: string, cat: string)-
ReadEventRequesters(reader: string, event: string)-
UpdatePersonName(updater: string, target: string)-
UpdatePersonRole(updater: string, target: string)-
UpdateEventCore(updater: string, event: string)-
UpdateEventCategories(updater: string, event: string, cat: string)-
PromoteManager(promoter: string, target: string, event: string)-
DemoteManager(demoter: string, target: string, event: string)-
RemoveAttendant(remover: string, target: string, event: string)-
AcceptRequest(accepter: string, target: string, event: string)-
RejectRequest(rejecter: string, target: string, event: string)-
AddModerator(adder: string, target: string, cat: string)-
RemoveModerator(remover: string, target: string, cat: string)-
CreateCategory(creator: string)-
DeleteCategory(deleter: string, cat: string)-
UpdateCategoryName(updater: string, cat: string)-
CreateAd(creator: string)-
DeleteAd(deleter: string, ad: string)-
UpdateAdContent(updater: string, ad: string)-
AnalyzeEvent(analyzer: string, event: string)-
RecommendEvents(user: string)-
SendMassAd(sender: string, target: string, cat: string)-
# ── Privacy / consent events (suppressable) ───────────────────────────────────
Collect(activity: string, data: string, owner: string, purpose: string)-
Consent(user: string, purpose: string)-
Read(id: string, owner: string, activity: string, purpose: string, user: string)-
Revoke(user: string, purpose: string)-
Write(id: string, owner: string, activity: string, purpose: string, user: string)-
# ── Relationship state events (observable) ────────────────────────────────────
BecameAttendant(user: string, event: string)
BecameModerator(user: string, cat: string)
BecameOwner(user: string, event: string)
BecameManager(user: string, event: string)
BecameRequester(user: string, event: string)
BecameSubscriber(user: string, cat: string)
HasRole(user: string, role: string)
LeftAttendant(user: string, event: string)
LeftManager(user: string, event: string)
LeftModerator(user: string, cat: string)
LeftOwner(user: string, event: string)
LeftRequester(user: string, event: string)
LeftSubscriber(user: string, cat: string)
LostRole(user: string, role: string)
PersonalData(d: string, ds: string)
TP(t: int)
