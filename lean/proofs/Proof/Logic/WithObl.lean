/-
  The structure with the virtual obligation events (`withObl σ Γ`): `σ` with `Cau_x(ds)` where
  `x(ds)` holds and `Sup_x(ds)` where it does not, for the obligations `(x, Cau_x, +)` and
  `(x, Sup_x, −)` of `Γ`. The rule that causes an obligation is guarded by its let being false
  (and the one that suppresses it by its let being true), so the logic's clause for it holds on
  `withObl σ Γ` where the rule does not fire. It agrees with `σ` elsewhere (`withObl_agree`), and
  what rules do on `σ` holds on it (`withObl_signed`).
-/
import Proof.Logic.Main
import Proof.Logic.Lets

namespace EnfflashVerified.Logic
open Draft (Vocabulary Term Formula Str Interval Sign)

variable {Voc : Vocabulary}

/-- The virtual event `ev` of the obligation `o` at `i` on `σ`. -/
def VirtualObl (σ : Str Voc) (i : ℕ) (o : Obl Voc) (ev : Voc.ℰ × List Voc.𝔻) : Prop :=
  ev.1 = o.2.1 ∧ match o.2.2 with
    | .plus => (o.1, ev.2) ∈ σ.D i
    | .minus => (o.1, ev.2) ∉ σ.D i

/-- `σ` with the virtual events of the obligations `Γ`. -/
def withObl (σ : Str Voc) (Γ : Set (Obl Voc)) : Str Voc :=
  ⟨σ.τ, fun i => σ.D i ∪ {ev | ∃ o ∈ Γ, VirtualObl σ i o ev}⟩

variable {σ : Str Voc} {Γ : Set (Obl Voc)}

theorem withObl_τ : (withObl σ Γ).τ = σ.τ := rfl

theorem withObl_sub {i : ℕ} {ev : Voc.ℰ × List Voc.𝔻} (h : ev ∈ σ.D i) : ev ∈ (withObl σ Γ).D i := .inl h

/-- Off the obligation events, `withObl σ Γ` is `σ`. -/
theorem withObl_agree {i : ℕ} {ev : Voc.ℰ × List Voc.𝔻} (h : ∀ o ∈ Γ, ev.1 ≠ o.2.1) :
    ev ∈ (withObl σ Γ).D i ↔ ev ∈ σ.D i := by
  constructor
  · rintro (h' | ⟨o, ho, he, -⟩)
    · exact h'
    · exact absurd he (h o ho)
  · exact .inl

theorem withObl_pred {e : Voc.ℰ} (h : ∀ o ∈ Γ, e ≠ o.2.1) (ts : List (Term Voc.toNames)) (w : Voc.𝕍 → Voc.𝔻) (i : ℕ) :
    (Formula.pred e ts).sat (withObl σ Γ) w i ↔ (Formula.pred e ts).sat σ w i := by
  exact withObl_agree h

/-- **What a rule does on `σ` holds on `withObl σ Γ`**: an event caused, or one suppressed that
    is not an obligation event. -/
theorem withObl_signed {α : Sign} {e : Voc.ℰ} (h : α = .minus → ∀ o ∈ Γ, e ≠ o.2.1) {ts : List (Term Voc.toNames)}
    {w : Voc.𝕍 → Voc.𝔻} {i : ℕ} (hs : Signed α e ts σ w i) : Signed α e ts (withObl σ Γ) w i := by
  cases α with
  | plus => exact withObl_sub hs
  | minus =>
    exact fun h' => hs ((withObl_pred (h rfl) ts w i).1 h')

/-- **The virtual event of a causing obligation**: where its let holds, so does its event. -/
theorem withObl_plus {x c : Voc.ℰ} (ho : (x, c, Sign.plus) ∈ Γ) {ts : List (Term Voc.toNames)}
    {w : Voc.𝕍 → Voc.𝔻} {i : ℕ} (h : (Formula.pred x ts : UFormula Voc).sat σ w i) :
    (Formula.pred c ts : UFormula Voc).sat (withObl σ Γ) w i := .inr ⟨_, ho, rfl, h⟩

/-- **The virtual event of a suppressing obligation**: where its let fails, its event holds. -/
theorem withObl_minus {x c : Voc.ℰ} (ho : (x, c, Sign.minus) ∈ Γ) {ts : List (Term Voc.toNames)}
    {w : Voc.𝕍 → Voc.𝔻} {i : ℕ} (h : ¬ (Formula.pred x ts : UFormula Voc).sat σ w i) :
    (Formula.pred c ts : UFormula Voc).sat (withObl σ Γ) w i := .inr ⟨_, ho, rfl, h⟩

/-- **The requests `withObl` adds are already met**, if no let of `Γ` is a request event. -/
theorem withObl_askedIn {ob : Obl Voc} (hob : ob ∈ Γ) (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1)
    (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o') :
    AskedIn (withObl σ Γ) σ ob := by
  intro i ds hev
  have hx : (ob.1, ds) ∈ (withObl σ Γ).D i ↔ (ob.1, ds) ∈ σ.D i := withObl_agree fun o ho => hdis ob hob o ho
  rcases hev with hev | ⟨o, ho, heo, hv⟩
  · exact .inl hev
  · right
    have : o = ob := hfun o ho ob hob heo.symm
    subst this
    rw [hx]
    revert hv
    cases o.2.2 with
    | plus => exact fun h => .inl ⟨rfl, h⟩
    | minus => exact fun h => .inr ⟨rfl, h⟩

end EnfflashVerified.Logic
