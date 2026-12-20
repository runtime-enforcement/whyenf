/- TRUSTED: the functions of `enfflash/core/src/coll.rs`, defined by their models.
   `coll.rs` tests that they behave like the models. -/
import Aeneas
import EnfflashCore.Extracted.Types
open Aeneas Aeneas.Std Result
open EnfflashCore enfflash_core
open Classical

noncomputable section
variable {R : Type}

def coll.dup (_ : coll.Row R) (r : R) : Result R := ok r

def coll.Set.new (_ : coll.Row R) : Result (coll.Set R) := ok ∅
def coll.Set.insert (_ : coll.Row R) (s : coll.Set R) (r : R) : Result (Bool × coll.Set R) :=
  ok (decide (r ∉ s), Insert.insert r s)
def coll.Set.remove (_ : coll.Row R) (s : coll.Set R) (r : R) : Result (Bool × coll.Set R) :=
  ok (decide (r ∈ s), s \ {r})
def coll.Set.clear (_ : coll.Row R) (_ : coll.Set R) : Result (coll.Set R) := ok ∅

def coll.Counts.new (_ : coll.Row R) : Result (coll.Counts R) := ok fun _ => none
def coll.Counts.get (_ : coll.Row R) (c : coll.Counts R) (r : R) : Result (Option Std.U64) := ok (c r)
def coll.Counts.set (_ : coll.Row R) (c : coll.Counts R) (r : R) (n : Std.U64) : Result (coll.Counts R) :=
  ok (Function.update c r (some n))
def coll.Counts.remove (_ : coll.Row R) (c : coll.Counts R) (r : R) :
    Result (Option Std.U64 × coll.Counts R) :=
  ok (c r, Function.update c r none)
def coll.Counts.clear (_ : coll.Row R) (_ : coll.Counts R) : Result (coll.Counts R) := ok fun _ => none

def coll.Schedule.new (_ : coll.Row R) : Result (coll.Schedule R) := ok fun _ => []
def coll.Schedule.push (_ : coll.Row R) (s : coll.Schedule R) (time : Std.U64) (r : R) :
    Result (coll.Schedule R) :=
  ok (Model.Schedule.push s time r)
/-- Fails if the rows do not fit in a vector, which cannot happen in Rust. -/
def coll.Schedule.pop_until (_ : coll.Row R) (s : coll.Schedule R) (until_ : Std.U64) :
    Result (Option (alloc.vec.Vec R) × coll.Schedule R) :=
  match Model.Schedule.first s until_ with
  | none => ok (none, s)
  | some k =>
    if h : (s k).length ≤ Usize.max then ok (some (.from (s k) h), Function.update s k [])
    else fail .panic
def coll.Schedule.unpush (_ : coll.Row R) (s : coll.Schedule R) (time : Std.U64) (r : R) :
    Result (coll.Schedule R) :=
  ok (Model.Schedule.unpush s time r)
def coll.Schedule.purge (_ : coll.Row R) (s : coll.Schedule R) (r : R) :
    Result (coll.Purged × coll.Schedule R) :=
  ok (Model.Schedule.purge s r)
def coll.Schedule.restore (_ : coll.Row R) (s : coll.Schedule R) (r : R) (p : coll.Purged) :
    Result (coll.Schedule R) :=
  ok (Model.Schedule.restore s r p)
def coll.Schedule.clear (_ : coll.Row R) (_ : coll.Schedule R) : Result (coll.Schedule R) := ok fun _ => []

def coll.Changes.push {R : Type} (c : coll.Changes R) (active : Bool) (r : R) :
    Result (coll.Changes R) :=
  ok (c ++ [(active, r)])

end
