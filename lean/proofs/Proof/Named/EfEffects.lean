/-
  **Which events a program causes and suppresses** (`mu_inDB`, `nu_inDB`): if each rule causes only events of `ℂ` and suppresses
  only events of `𝕊`, with their numbers of arguments, or its event is hidden, then `μ` and `ν` give only what the enforcer
  accepts (`InDB`), and the obligations stay so. (Alice's file.)
-/
import trusted.Ef.Enforcer

noncomputable section
namespace Draft.Effects
open Draft

variable {V : Vocabulary} (H Cau Sup : Set V.ℰ)

def setOf : Sign → Set V.ℰ
  | .plus => Cau
  | .minus => Sup

/-- A rule causes (`+`) a name in `ℂ`, suppresses (`−`) a name in `𝕊`, with the name's number of arguments, or its name is
    hidden. -/
def RuleOK : Item V.toNames → Prop
  | .rule _ s p ts _ _ _ _ => p ∉ H → p ∈ setOf Cau Sup s ∧ ts.length = V.ι p
  | _ => True

/-- The obligations, likewise. -/
def OInv (Ω : Set (Obligation V)) : Prop :=
  ∀ o ∈ Ω, o.e.1 ∉ H → o.e.1 ∈ setOf Cau Sup o.sign ∧ o.e.2.length = V.ι o.e.1

/-- What the state of a pass keeps. -/
def Good (x : Set (Obligation V) × Set (REv V) × Set (REv V)) : Prop :=
  OInv H Cau Sup x.1 ∧ InDB H Cau x.2.1 ∧ InDB H Sup x.2.2

theorem evalList_length (v : Val V) : ∀ (ts : List (Term V.toNames)) (a : List V.𝔻), evalList? v ts = some a →
    a.length = ts.length
  | [], a, h => by simp [evalList?] at h; subst h; rfl
  | t :: ts, a, h => by
      simp only [evalList?, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨b, -, bs, hbs, rfl⟩ := h
      simp [evalList_length v ts bs hbs]

theorem update_good (P : Program V.toNames) (last : Bool) (n : ℕ) (r : Item V.toNames) (hr : RuleOK H Cau Sup r)
    (Ω : Set (Obligation V)) (𝒮 : WorkingSet V) (hx : Good H Cau Sup (Ω, 𝒮.C, 𝒮.S)) :
    Good H Cau Sup (Update P last n r Ω 𝒮) := by
  obtain ⟨hΩ, hC, hS⟩ := hx
  cases r
  case rule ℓ α p ts delay next c φ =>
    -- the new events and obligations
    have hA : ∀ e ∈ {e : REv V | ∃ v ∈ c.sem (Interp P 𝒮) ∅, ∃ a, evalList? v ts = some a ∧ e = (p, a)},
        e.1 ∉ H → e.1 ∈ setOf Cau Sup α ∧ e.2.length = V.ι e.1 := by
      rintro _ ⟨v, -, a, ha, rfl⟩ hp
      exact ⟨(hr hp).1, (evalList_length v ts a ha).trans (hr hp).2⟩
    have hL : ∀ k, OInv H Cau Sup (Ω ∪ {o | ∃ v ∈ c.sem (Interp P 𝒮) ∅, ∃ a, evalList? v ts = some a ∧
        o = ⟨(p, a), α, φ, v, k⟩}) := by
      rintro k o (ho | ⟨v, -, a, ha, rfl⟩) hp
      · exact hΩ o ho hp
      · exact ⟨(hr hp).1, (evalList_length v ts a ha).trans (hr hp).2⟩
    cases α <;> cases delay <;> (try cases next) <;> simp only [Update] <;> (try split_ifs) <;>
      first
      | exact ⟨hL _, hC, hS⟩
      | exact ⟨hΩ, fun x hx hp => hx.elim (fun hx => hC x hx hp) (fun hx => hA x hx hp), hS⟩
      | exact ⟨hΩ, hC, fun x hx hp => hx.elim (fun hx => hS x hx hp) (fun hx => hA x hx hp)⟩
  all_goals exact ⟨hΩ, hC, hS⟩

theorem pass_good (P : Program V.toNames) (last : Bool) (n : ℕ) (T : Tables V) (τ : ℕ) (D : Set (REv V)) :
    ∀ rs : List (Item V.toNames), (∀ r ∈ rs, RuleOK H Cau Sup r) → ∀ x, Good H Cau Sup x →
    Good H Cau Sup (rs.foldl (fun x r => Update P last n r x.1 ⟨T, τ, D, x.2.1, x.2.2⟩) x)
  | [], _, x, hx => hx
  | r :: rs, hrs, x, hx => by
      rw [List.foldl_cons]
      exact pass_good P last n T τ D rs (fun r h => hrs r (List.mem_cons_of_mem _ h)) _
        (update_good H Cau Sup P last n r (hrs r List.mem_cons_self) x.1 ⟨T, τ, D, x.2.1, x.2.2⟩ hx)

theorem until_good {α : Type} (Q : α → Prop) (f : α → α) (hf : ∀ x, Q x → Q (f x)) (x : α) (hx : Q x) :
    ∀ y ∈ repeatUntilUnchanged f x, Q y := by
  have key : ∀ k, Q (f^[k] x) := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  intro y hy
  unfold repeatUntilUnchanged at hy
  split at hy
  · simp only [Option.mem_def, Option.some.injEq] at hy
    rw [← hy]; exact key _
  · simp at hy

theorem sections_sub : ∀ (l : List (Item V.toNames)) (cur : Option (SecKind × List (Item V.toNames))),
    ∀ s ∈ sections l cur, ∀ r ∈ s.2, r ∈ l ∨ ∃ g ∈ cur, r ∈ g.2
  | [], none => by simp [sections]
  | [], some g => by simp [sections]
  | d :: l, cur => by
      intro s hs r hr
      cases d with
      | sec k =>
          cases cur with
          | none =>
              rcases sections_sub l _ s hs r hr with h | ⟨g, hg, hrg⟩
              · exact Or.inl (List.mem_cons_of_mem _ h)
              · simp at hg; subst hg; simp at hrg
          | some g0 =>
              simp only [sections, List.mem_cons] at hs
              rcases hs with rfl | hs
              · exact Or.inr ⟨s, rfl, hr⟩
              · rcases sections_sub l _ s hs r hr with h | ⟨g, hg, hrg⟩
                · exact Or.inl (List.mem_cons_of_mem _ h)
                · simp at hg; subst hg; simp at hrg
      | _ =>
          rcases sections_sub l _ s hs r hr with h | ⟨g, hg, hrg⟩
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · split at hg
            · cases cur with
              | none => simp at hg
              | some g0 =>
                  simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hg
                  subst hg
                  simp only [List.mem_append, List.mem_singleton] at hrg
                  rcases hrg with h | rfl
                  · exact Or.inr ⟨g0, rfl, h⟩
                  · exact Or.inl List.mem_cons_self
            · exact Or.inr ⟨g, hg, hrg⟩


theorem foldlM_good {X S : Type} (Q : X → Prop) (R : S → Prop) (G : X → S → Option X)
    (hG : ∀ x s, R s → Q x → ∀ y ∈ G x s, Q y) : ∀ (l : List S), (∀ s ∈ l, R s) → ∀ x, Q x → ∀ y ∈ l.foldlM G x, Q y
  | [], _, x, hx, y, hy => by simp only [List.foldlM_nil, Option.mem_def] at hy; cases hy; exact hx
  | s :: l, hl, x, hx, y, hy => by
      simp only [List.foldlM_cons] at hy
      cases hg : G x s with
      | none => rw [hg] at hy; cases hy
      | some z =>
          rw [hg] at hy
          exact foldlM_good Q R G hG l (fun s h => hl s (List.mem_cons_of_mem _ h)) z
            (hG x s (hl s List.mem_cons_self) hx z hg) y hy

theorem saturate_good (P : Program V.toNames) (hP : ∀ d ∈ P.items, RuleOK H Cau Sup d) (TP : ℕ → Set (REv V))
    (last : Bool) (n : ℕ) (𝒮 : WorkingSet V) (TN : Tables V) (Ω : Set (Obligation V)) (hx : Good H Cau Sup (Ω, 𝒮.C, 𝒮.S)) :
    ∀ r ∈ Saturate P TP last n 𝒮 TN Ω, InDB H Cau r.2.1 ∧ InDB H Sup r.2.2.1 ∧ OInv H Cau Sup r.2.2.2 := by
  intro r hr
  unfold Saturate at hr
  dsimp only at hr
  obtain ⟨y, hy, rfl⟩ := Option.mem_map.1 hr
  have hg := foldlM_good (Good H Cau Sup) (fun s : SecKind × List (Item V.toNames) => ∀ r ∈ s.2, RuleOK H Cau Sup r) _
    (fun x s hs hx y hy => by
      obtain ⟨k, rs⟩ := s
      cases k
      · exact until_good (Good H Cau Sup) _ (fun x hx => pass_good H Cau Sup P last n 𝒮.T 𝒮.τ _ rs hs x hx) x hx y hy
      · simp only [Option.mem_def, Option.some.injEq] at hy
        rw [← hy]; exact pass_good H Cau Sup P last n 𝒮.T 𝒮.τ _ rs hs x hx)
    (sections P.items none)
    (fun s hs r hr => (sections_sub P.items none s hs r hr).elim (hP r) (fun ⟨g, hg, _⟩ => by simp at hg)) _ hx y hy
  obtain ⟨Ω', C', S'⟩ := y
  exact ⟨hg.2.1, hg.2.2, hg.1⟩

theorem start_good (Ω O : Set (Obligation V)) (hO : O ⊆ Ω) (hΩ : OInv H Cau Sup Ω) :
    Good H Cau Sup (Ω, caused O, suppressed O) := by
  refine ⟨hΩ, ?_, ?_⟩
  · rintro _ ⟨o, ho, hs, rfl⟩ hp
    have := hΩ o (hO ho) hp
    rw [hs] at this; exact this
  · rintro _ ⟨o, ho, hs, rfl⟩ hp
    have := hΩ o (hO ho) hp
    rw [hs] at this; exact this

/-- **L5a, `μ`**: with such rules and obligations, `μ` causes only events of `ℂ` and suppresses only events of `𝕊`, with
    their numbers of arguments, apart from hidden names; and keeps the obligations so. -/
theorem mu_inDB (P : Program V.toNames) (hP : ∀ d ∈ P.items, RuleOK H Cau Sup d) (TP : ℕ → Set (REv V))
    (st : EState V) (hst : OInv H Cau Sup st.Ω) (n τ : ℕ) (D : Set (REv V)) :
    ∀ r ∈ mu P TP st n τ D, InDB H Cau r.2.1 ∧ InDB H Sup r.2.2 ∧ OInv H Cau Sup r.1.Ω := by
  intro r hr
  unfold mu at hr
  dsimp only at hr
  obtain ⟨y, hy, rfl⟩ := Option.mem_map.1 hr
  have := saturate_good H Cau Sup P hP TP false n _ st.TN st.Ω (start_good H Cau Sup st.Ω _ (fun o ho => ho.1) hst) y hy
  obtain ⟨T, C, S, Ω⟩ := y
  exact this

/-- **L5a, `ν`**. -/
theorem nu_inDB (P : Program V.toNames) (hP : ∀ d ∈ P.items, RuleOK H Cau Sup d) (TP : ℕ → Set (REv V))
    (st : EState V) (hst : OInv H Cau Sup st.Ω) (n τ : ℕ) :
    ∀ r ∈ nu P TP st n τ, (∀ C ∈ r.2, InDB H Cau C) ∧ OInv H Cau Sup r.1.Ω := by
  intro r hr
  unfold nu at hr
  dsimp only at hr
  split_ifs at hr
  · simp only [Option.mem_def, Option.some.injEq] at hr
    rw [← hr]
    exact ⟨fun C hC => by simp at hC, hst⟩
  · obtain ⟨y, hy, rfl⟩ := Option.mem_map.1 hr
    have := saturate_good H Cau Sup P hP TP true n _ st.TN st.Ω
      (start_good H Cau Sup st.Ω _ (fun o ho => ho.elim (fun h => h.1) (fun h => h.1)) hst) y hy
    obtain ⟨T, C, S, Ω⟩ := y
    exact ⟨fun C' hC' => by simp only [Option.mem_def, Option.some.injEq] at hC'; rw [← hC']; exact this.1, this.2.2⟩

end Draft.Effects
end
