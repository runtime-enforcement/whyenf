/-
  No event is caused and suppressed: the cause/suppress check of §4.5.
-/
import Paper.Proof.Sat

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val Program Clause Item Obligation
  REv Tables WorkingSet Interp Update Saturate)
open EnfflashVerified.EfNew (Seq Trace runA)

open Classical

variable {Voc : Vocabulary}

theorem withLets_sat (ℒ : List (LetDef Voc)) (φ : Formula Voc) :
    ∀ (S : Str Voc) v i, (withLets ℒ φ).sat S v i ↔ φ.sat (applyLets ℒ S) v i := by
  induction ℒ with
  | nil => intros; rfl
  | cons d ℒ ih => intro S v i; exact ih _ v i

/-- A valuation that fires a compiled trigger satisfies the trigger formula. -/
theorem trigSem_sat {S : Str Voc} {j : ℕ} {c : EClause Voc} {v : Val Voc} (hv : v ∈ TrigSem S j c.π c.ψ) :
    c.trig.sat S v.tot j := by
  by_cases hπ : c.π = [[]]
  · rw [hπ] at hv
    exact ⟨by rw [hπ]; simp [sat_disj, sat_conj], hv.2⟩
  · rw [trigSem_ne S j hπ] at hv
    obtain ⟨⟨κ, hκ, -, hs⟩, hψ⟩ := hv
    exact ⟨(sat_disj _ _ _ _).2 ⟨κ, hκ, hs⟩, hψ⟩

/-- A firing of a clause, as needed by the SMT query. -/
def Fired (ℒ : List (LetDef Voc)) (c : EClause Voc) (a : List Voc.𝔻) : Prop :=
  ∃ (σ₁ : Str Voc) (i₁ : ℕ) (v₁ : Voc.𝕍 → Voc.𝔻), σ₁.NoLets ℒ ∧
    (withLets ℒ c.trig).sat σ₁ v₁ i₁ ∧ c.ε.args.map (Term.eval Voc v₁) = a

namespace Setup
variable (U : Setup Voc)

theorem SCCBefore.rank {e₀ e : Voc.ℰ} (h : SCCBefore U.L.lets U.R e₀ e) : U.rk e₀ < U.rk e := by
  obtain ⟨h1, h2⟩ := h
  have hle : U.rk e₀ ≤ U.rk e := by
    clear h2
    induction h1 with
    | refl => exact le_rfl
    | tail _ he ih => exact le_trans ih (U.topo.2 _ _ he)
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact h
  · exact absurd ((U.topo.1 e₀ e).2 h).2 h2

theorem SCCBefore.noLet {e₀ e : Voc.ℰ} (h : SCCBefore U.L.lets U.R e₀ e) : ¬ IsLet U.L.lets e₀ := by
  obtain ⟨h1, h2⟩ := h
  cases h1.cases_head with
  | inl h' => subst h'; exact absurd Relation.ReflTransGen.refl h2
  | inr h' =>
    obtain ⟨c', ⟨c, a, hc, ⟨q, hq, hd⟩, -⟩, -⟩ := h'
    exact hd.base_end

namespace PtIn
variable {U} (I : U.PtIn) (last : Bool) (len : ℕ)

theorem noLets_X {x : Trip Voc} (hx : U.Good x.2.1) : (strOf I.H I.τ (I.Xof x)).NoLets U.L.lets :=
  U.good_noLet (I.good_X hx) I.H I.hH I.τ

theorem fired_of_A {c : EClause Voc} {x : Trip Voc} {a : List Voc.𝔻}
    (ha : a ∈ I.A c x) : ∃ w : Voc.𝕍 → Voc.𝔻,
      (withLets U.L.lets c.trig).sat (strOf I.H I.τ (I.Xof x)) w I.H.length ∧
      c.ε.args.map (Term.eval Voc w) = a := by
  obtain ⟨v, hv, hva⟩ := ha
  exact ⟨v.tot, (withLets_sat _ _ _ _ _).2 (trigSem_sat hv), (evalList?_some hva).2⟩

/-- **No event is caused and suppressed** at a time-point, if the events caused
    initially come from deferred clauses. -/
theorem conflict_free (C₀ : Set (REv Voc)) (hC₀ : U.Good C₀)
    (hC₀f : ∀ e ∈ C₀, ∃ c ∈ U.R, c.ε.deferred = true ∧ c.ε.pol = .C ∧ c.ε.name = e.1 ∧
      Fired U.L.lets c e.2)
    (Ω₀ : Set (Obligation Voc)) (TN : Tables Voc) {T' : Tables Voc} {C S : Set (REv Voc)}
    {Ω : Set (Obligation Voc)}
    (h : Saturate U.P Draft.noTP last len ⟨TablesOf U.L.lets I.H, I.τ, I.D, C₀, ∅⟩ TN Ω₀ = some (T', C, S, Ω)) :
    ∀ e ∈ S, e ∉ C := by
  obtain ⟨-, -, -, -, hprov⟩ := I.saturate_sem last len C₀ hC₀ Ω₀ TN h
  intro e heS heC
  -- the suppression
  obtain ⟨c₂, hc₂, x₂, -, hx₂g, hag₂, hΔ₂⟩ := hprov (.inr (.inr e)) ⟨heS, by simp⟩
  simp only [InΔ, Δ] at hΔ₂
  cases hε₂ : c₂.ε with
  | cau _ _ | ev _ _ _ | nexts _ _ _ => rw [hε₂] at hΔ₂; exact absurd hΔ₂ (Set.notMem_empty _)
  | sup e₂ ts₂ =>
    rw [hε₂] at hΔ₂
    obtain ⟨he₂, ha₂⟩ := hΔ₂
    obtain ⟨w₂, hw₂s, hw₂a⟩ := I.fired_of_A ha₂
    have hpol₂ : c₂.ε.pol = .S := by rw [hε₂]; rfl
    have hname₂ : c₂.ε.name = e.1 := by rw [hε₂, he₂]; rfl
    by_cases h0 : e ∈ C₀
    · -- a deferred cause
      obtain ⟨c₁, hc₁, hdef, hpol₁, hname₁, σ₁, i₁, v₁, hv₁n, hv₁s, hv₁a⟩ := hC₀f e h0
      refine U.conflict c₁ hc₁ c₂ hc₂ hpol₁ hpol₂ (hname₁.trans hname₂.symm) ?_
      rw [hdef]; simp only [↓reduceIte]
      exact ⟨σ₁, _, i₁, _, v₁, w₂, hv₁n, I.noLets_X hx₂g, trivial, hv₁s, hw₂s, hv₁a.trans hw₂a.symm⟩
    · -- an immediate cause in the same section
      obtain ⟨c₁, hc₁, x₁, -, hx₁g, hag₁, hΔ₁⟩ := hprov (.inr (.inl e)) ⟨heC, h0⟩
      simp only [InΔ, Δ] at hΔ₁
      cases hε₁ : c₁.ε with
      | sup _ _ | ev _ _ _ | nexts _ _ _ => rw [hε₁] at hΔ₁; exact absurd hΔ₁ (Set.notMem_empty _)
      | cau e₁ ts₁ =>
        rw [hε₁] at hΔ₁
        obtain ⟨he₁, ha₁⟩ := hΔ₁
        obtain ⟨w₁, hw₁s, hw₁a⟩ := I.fired_of_A ha₁
        have hname₁ : c₁.ε.name = e.1 := by rw [hε₁, he₁]; rfl
        refine U.conflict c₁ hc₁ c₂ hc₂ (by rw [hε₁]; rfl) hpol₂ (hname₁.trans hname₂.symm) ?_
        have hnd : c₁.ε.deferred = false := by rw [hε₁]; rfl
        rw [hnd]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨strOf I.H I.τ (I.Xof x₁), strOf I.H I.τ (I.Xof x₂), _, _, w₁, w₂, I.noLets_X hx₁g, I.noLets_X hx₂g,
          ⟨⟨rfl, fun j ev hev => ?_⟩, rfl⟩, hw₁s, hw₂s, hw₁a.trans hw₂a.symm⟩
        have hr : U.rk ev.1 < U.rk e.1 := by rw [← hname₁]; exact SCCBefore.rank U hev
        have a1 := hag₁ ev (by rw [hname₁]; exact hr)
        have a2 := hag₂ ev (by rw [hname₂]; exact hr)
        simp only [strOf]
        split_ifs
        all_goals try exact Iff.rfl
        simp only [Xof, Set.mem_union, Set.mem_diff]
        rw [a1.1, a1.2, a2.1, a2.2]

end PtIn

end Setup

end Paper
