/-
  Lemmas about the enforcer of a program (§4.6).
-/
import Paper.Compile

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)

variable {Voc : Vocabulary}

open Draft (REv)

/-- The events `(e, ā)` of `A`, as a database (a helper of the proofs; OneEF's `shown ∅`, `shown_empty`). -/
def REv.toDB (A : Set (REv Voc)) : DB Voc.toSignature := {ev | (ev.e, ev.args) ∈ A}

/-- `A ∈ 𝔻𝔹_E`: OneEF's `InDB` with no hidden names. -/
def REv.InDB (A : Set (REv Voc)) (E : Set Voc.ℰ) : Prop := Draft.InDB ∅ E A

theorem REv.toDB_mem {A : Set (REv Voc)} {E : Set Voc.ℰ} (h : REv.InDB A E) :
    REv.toDB A ∈ DBOf Voc.toSignature E := fun _ hev => (h _ hev (Set.notMem_empty _)).1

/-- With no hidden names, OneEF's output database is `REv.toDB`. -/
theorem shown_empty {A : Set (REv Voc)} {E : Set Voc.ℰ} (h : Draft.InDB ∅ E A) :
    (Draft.shown ∅ E A h).1 = REv.toDB A := by
  ext ev; simp [Draft.shown, REv.toDB]

end Paper
