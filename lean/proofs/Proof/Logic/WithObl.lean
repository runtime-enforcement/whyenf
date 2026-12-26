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
open Paper

variable {Voc : Vocabulary}

/-- The virtual event `ev` of the obligation `o` at `i` on `σ`. -/
def VirtualObl (σ : Str Voc.toSignature) (i : ℕ) (o : Obl Voc) (ev : Paper.Event Voc.toSignature) : Prop :=
  ev.e = o.2.1 ∧ match o.2.2 with
    | .plus => ∃ ev' ∈ σ.D i, ev'.e = o.1 ∧ ev'.args = ev.args
    | .minus => ¬ ∃ ev' ∈ σ.D i, ev'.e = o.1 ∧ ev'.args = ev.args

/-- `σ` with the virtual events of the obligations `Γ`. -/
def withObl (σ : Str Voc.toSignature) (Γ : Set (Obl Voc)) : Str Voc.toSignature :=
  ⟨σ.τ, fun i => σ.D i ∪ {ev | ∃ o ∈ Γ, VirtualObl σ i o ev}⟩

variable {σ : Str Voc.toSignature} {Γ : Set (Obl Voc)}

theorem withObl_τ : (withObl σ Γ).τ = σ.τ := rfl

theorem withObl_sub {i : ℕ} {ev : Paper.Event Voc.toSignature} (h : ev ∈ σ.D i) : ev ∈ (withObl σ Γ).D i := .inl h

/-- Off the obligation events, `withObl σ Γ` is `σ`. -/
theorem withObl_agree {i : ℕ} {ev : Paper.Event Voc.toSignature} (h : ∀ o ∈ Γ, ev.e ≠ o.2.1) :
    ev ∈ (withObl σ Γ).D i ↔ ev ∈ σ.D i := by
  constructor
  · rintro (h' | ⟨o, ho, he, -⟩)
    · exact h'
    · exact absurd he (h o ho)
  · exact .inl

theorem withObl_pred {e : Voc.ℰ} (h : ∀ o ∈ Γ, e ≠ o.2.1) (ts : List (Term Voc)) (w : Val Voc) (i : ℕ) :
    (UFormula.pred e ts).sat (withObl σ Γ) w i ↔ (UFormula.pred e ts).sat σ w i := by
  simp only [UFormula.sat]
  constructor
  · rintro ⟨ds, hds, ev, hev, he, ha⟩
    exact ⟨ds, hds, ev, (withObl_agree (by rw [he]; exact h)).1 hev, he, ha⟩
  · rintro ⟨ds, hds, ev, hev, he, ha⟩
    exact ⟨ds, hds, ev, withObl_sub hev, he, ha⟩

/-- **What a rule does on `σ` holds on `withObl σ Γ`**: an event caused, or one suppressed that
    is not an obligation event. -/
theorem withObl_signed {α : Sign} {e : Voc.ℰ} (h : α = .minus → ∀ o ∈ Γ, e ≠ o.2.1) {ts : List (Term Voc)}
    {w : Val Voc} {i : ℕ} (hs : Signed α e ts σ w i) : Signed α e ts (withObl σ Γ) w i := by
  cases α with
  | plus =>
    obtain ⟨ds, hds, ev, hev, he, ha⟩ := hs
    exact ⟨ds, hds, ev, withObl_sub hev, he, ha⟩
  | minus =>
    exact fun h' => hs ((withObl_pred (h rfl) ts w i).1 h')

/-- **The virtual event of a causing obligation**: where its let holds, so does its event. -/
theorem withObl_plus {x c : Voc.ℰ} (ho : (x, c, Sign.plus) ∈ Γ) (har : Voc.ι c = Voc.ι x) {ts : List (Term Voc)}
    {w : Val Voc} {i : ℕ} (h : (UFormula.pred x ts).sat σ w i) : (UFormula.pred c ts).sat (withObl σ Γ) w i := by
  obtain ⟨ds, hds, ev, hev, he, ha⟩ := h
  have hl : ds.length = Voc.ι c := by rw [har, ← ha, ← he]; exact ev.arity
  exact ⟨ds, hds, ⟨c, ds, hl⟩, .inr ⟨_, ho, rfl, ev, hev, he, ha⟩, rfl, rfl⟩

/-- **The virtual event of a suppressing obligation**: where its let fails, its event holds. -/
theorem withObl_minus {x c : Voc.ℰ} (ho : (x, c, Sign.minus) ∈ Γ) {ts : List (Term Voc)} {w : Val Voc} {i : ℕ}
    {ds : List Voc.𝔻} (hds : Term.evalList w ts = some ds) (hl : ds.length = Voc.ι c)
    (h : ¬ (UFormula.pred x ts).sat σ w i) : (UFormula.pred c ts).sat (withObl σ Γ) w i := by
  refine ⟨ds, hds, ⟨c, ds, hl⟩, .inr ⟨_, ho, rfl, fun ⟨ev, hev, he, ha⟩ => h ⟨ds, hds, ev, hev, he, ha⟩⟩, rfl, rfl⟩

/-- **The requests `withObl` adds are already met**, if no let of `Γ` is a request event. -/
theorem withObl_askedIn {ob : Obl Voc} (hob : ob ∈ Γ) (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1)
    (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o') :
    AskedIn (withObl σ Γ) σ ob := by
  intro i ds ⟨ev, hev, he, ha⟩
  have hx : ∀ e, e = ob.1 → ((∃ ev ∈ (withObl σ Γ).D i, ev.e = e ∧ ev.args = ds) ↔
      ∃ ev ∈ σ.D i, ev.e = e ∧ ev.args = ds) := by
    intro e hee
    constructor
    · rintro ⟨ev', hev', he', ha'⟩
      exact ⟨ev', (withObl_agree (fun o ho => by rw [he', hee]; exact hdis ob hob o ho)).1 hev', he', ha'⟩
    · rintro ⟨ev', hev', he', ha'⟩
      exact ⟨ev', withObl_sub hev', he', ha'⟩
  rcases hev with hev | ⟨o, ho, heo, hv⟩
  · exact .inl ⟨ev, hev, he, ha⟩
  · right
    have : o = ob := hfun o ho ob hob (by rw [← heo, he])
    subst this
    revert hv
    cases hs : o.2.2 with
    | plus =>
      intro ⟨ev', hev', he', ha'⟩
      exact .inl ⟨rfl, (hx _ rfl).2 ⟨ev', hev', he', by rw [ha', ha]⟩⟩
    | minus =>
      intro hn
      refine .inr ⟨rfl, fun h => hn ?_⟩
      obtain ⟨ev', hev', he', ha'⟩ := (hx _ rfl).1 h
      exact ⟨ev', hev', he', by rw [ha', ha]⟩

end EnfflashVerified.Logic
