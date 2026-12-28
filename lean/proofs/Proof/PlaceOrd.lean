/-
  **When the numbers `tpv` of the time-points of a run are in order** (`tpOrd_of`): up to a time `T` there are fewer
  than `B` time-points, and `tpv` is right on them; after `T` there is at most one input at each time, and `tpv` keeps
  the time-point of an input below an inserted one.
-/
import Proof.EnfLimit
import Spec.Final

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore Trace

variable {V : Type} [Vals V] {Voc : Vocabulary} (X : Ext.XProgram Voc) (Cau Sup : Set Voc.ℰ)

theorem Trace.plI_eq {ρ : Trace Voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ)) (a : ℕ) :
    (plI X Cau Sup hρ hall a).2 = (a, τI X Cau Sup hρ hall a) :=
  Prod.ext (tabs_at X Cau Sup hρ hall a).2 rfl

theorem tpOrd_of {tpv : Ext.Place → V} {ge : V → V → Prop} {ρN : Trace Voc.toSignature} (T B : ℕ)
    (hone : ∀ t, T < t → ∀ k m, ρN.τ k = t → ρN.τ m = t → k = m)
    (hfew : ∀ (hρ : ρN.length = ⊤) (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρN k = some (some st, σ)) b,
      τI X Cau Sup hρ hall b ≤ T → b < B)
    (hsmall : ∀ p q a b t, t ≤ T → a < B → b < B → ge (tpv (p, a, t)) (tpv (q, b, t)) → b ≤ a)
    (hlate : ∀ a b t, T < t → 0 < b → ¬ ge (tpv (false, a, t)) (tpv (true, b, t))) :
    TpOrd X Cau Sup tpv ge (· = ρN) := by
  rintro ρ hρ rfl hall a b hab hge
  by_contra hlt
  rw [not_le] at hlt
  have ea : plI X Cau Sup hρ hall a = ((plI X Cau Sup hρ hall a).1, a, τI X Cau Sup hρ hall a) :=
    Prod.ext rfl (plI_eq X Cau Sup hρ hall a)
  have eb : plI X Cau Sup hρ hall b = ((plI X Cau Sup hρ hall b).1, b, τI X Cau Sup hρ hall a) :=
    Prod.ext rfl ((plI_eq X Cau Sup hρ hall b).trans (by rw [hab]))
  rw [ea, eb] at hge
  rcases le_or_gt (τI X Cau Sup hρ hall a) T with h | h
  · have := hsmall _ _ a b _ h (hfew hρ hall a h) (hfew hρ hall b (hab ▸ h)) hge
    omega
  · obtain ⟨h1, h2⟩ := same_time X Cau Sup hρ hall (hone _ h) hlt rfl hab.symm
    rw [h1, h2] at hge
    exact hlate a b _ h (by omega) hge

end EnfflashVerified
