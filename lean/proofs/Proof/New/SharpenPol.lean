import Proof.New.SharpenGo

/-! # The new policy is stronger (`sharpen_holds`) -/

namespace EnfflashVerified.Sharpen
open Draft.Formula Aeneas Aeneas.Std
open Efc.Pol (Pos Part Sc go okName names fvL prune mapNames)

variable {M : Meaning}

/-! ## Lets that are not used, and other names -/

theorem sat_prune : ∀ {φ : MFOTL} {σ v j}, (prune φ).On M σ v j ↔ φ.On M σ v j
  | top, _, _, _ | pred _ _, _, _, _ | eq _ _, _, _, _ | agg _ _ _ _ _, _, _, _ => Iff.rfl
  | neg φ, _, _, _ => not_congr sat_prune
  | .and _ _, _, _, _ => and_congr sat_prune sat_prune
  | ex _ _, _, _, _ => exists_congr fun _ => sat_prune
  | next _ _, _, _, _ => and_congr sat_prune Iff.rfl
  | prev _ _, _, _, _ => and_congr Iff.rfl (and_congr sat_prune Iff.rfl)
  | since _ φ ψ, _, _, _ => by simp only [prune, ops, sat_prune (φ := φ), sat_prune (φ := ψ)]
  | «until» _ φ ψ, _, _, _ => by simp only [prune, ops, sat_prune (φ := φ), sat_prune (φ := ψ)]
  | letin e xs φ ψ, _, _, _ => by simp only [prune, ops, sat_prune (φ := φ), sat_prune (φ := ψ)]
  | note h φ, σ, v, j => by
      unfold prune
      split
      · rename_i e xs χ ψ
        simp only
        split
        · simp only [ops, sat_prune (φ := χ), sat_prune (φ := ψ)]
        · rename_i hc
          simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
          refine (uses_sat (P := {q | q ∈ names (prune ψ)}) (σ := σ) (σ' := ext M σ e xs χ σ) (fun _ h => h) rfl (fun q hq a j => ?_) v j).trans
            (sat_prune (φ := ψ))
          rw [mem_ext]
          simp [show q ≠ e from fun h => hc.1 (h ▸ hq)]
      · exact sat_prune (φ := φ)

theorem allApart_sat {evs} {σ : Trace} (hσ : Named evs σ) {v j} : ∀ {fs gs n}, Efc.Pol.allApart evs n fs = some gs →
    (∀ g ∈ gs, g.On M σ.toRead v j) → ∀ f ∈ fs, f.On M σ.toRead v j
  | [], _, _, _, _ => by simp
  | f :: fs, gs, n, h, hg => by
      simp only [Efc.Pol.allApart, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨g, h1, gs, h2, rfl⟩ := h
      intro f' hf'
      rcases List.mem_cons.1 hf' with rfl | hf'
      · exact (apart_sat h1 hσ).1 (hg g (by simp))
      · exact allApart_sat hσ h2 (fun g h => hg g (by simp [h])) f' hf'

theorem sat_conj {σ : Read} {v j} : ∀ {l}, (Efc.Pol.conj l).On M σ v j → ∀ φ ∈ l, φ.On M σ v j
  | [], _ => by simp
  | [φ], h => by simp only [List.mem_singleton]; rintro _ rfl; exact h
  | φ :: ψ :: l, h => by
      intro χ hχ
      rcases List.mem_cons.1 hχ with rfl | hχ
      exacts [h.1, sat_conj (l := ψ :: l) h.2 χ hχ]

/-! ## The cases -/

/-- One of the cases is as it is at `i`. -/
theorem cases_true (σ : Trace) (i : ℕ) (v : String → Value) : ∀ ps : List (Option ℕ × MFOTL), ∃ T ∈ Efc.Pol.cases ps,
    ∀ x ∈ T, x.t = true ↔ (eventually (upTo x.b) x.e).On M σ.toRead v i
  | [] => ⟨[], by simp [Efc.Pol.cases], by simp⟩
  | (b, e) :: ps => by
      obtain ⟨T, h1, h2⟩ := cases_true σ i v ps
      by_cases h : (eventually (upTo b) e).On M σ.toRead v i
      · exact ⟨⟨b, e, true⟩ :: T, List.mem_flatMap.2 ⟨T, h1, by simp⟩, by simpa [h] using h2⟩
      · exact ⟨⟨b, e, false⟩ :: T, List.mem_flatMap.2 ⟨T, h1, by simp⟩, by simpa [h] using h2⟩

theorem Sharp.of_scope {T : List Part} {Γ Γ' c lo φ φ'} (h : Sharp M T Γ c lo φ φ') (e : Γ = Γ') : Sharp M T Γ' c lo φ φ' := e ▸ h

theorem form1_sat {evs can n φ T φ'} (h : Efc.Pol.form1 evs can n φ T = some φ') {σ : Trace} (hσ : Named evs σ) : ∀ v i, (∀ x ∈ T, x.t = true ↔ (eventually (upTo x.b) x.e).On M σ.toRead v i) → φ'.On M σ.toRead v i → φ.On M σ.toRead v i := by
  unfold Efc.Pol.form1 at h
  simp only at h
  split at h
  · rename_i hc
    have h1 := h
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.isEmpty_iff, Bool.not_eq_true', ← Bool.not_eq_true] at hc
    obtain ⟨⟨-, hf⟩, hT⟩ := hc
    intro v i ht g
    have hs := go_sharp (M := M) φ (fun q hq => (hf q hq).1.1) h1
    refine Sharp.sound (P := {q | q ∈ (names φ).filter (!(Efc.Pol.lets φ).contains ·)}) (N := {q | q ∈ Efc.Pol.lets φ ++ Efc.Pol.newNames n _}) (hs.of_scope ?_) (fun x hx => fun q hq => (hT x hx).2 q hq)
      (fun r hr q hq => fun e => (hf r hr).2 (e ▸ hq)) (fun r hr => hσ.not_on (hf r hr).1.1 (hf r hr).1.2) (fun x hx v' => (ht x hx).trans ?_) g
    · unfold scope outer; congr 1; funext r c lo r'; simp
    · have : ∀ v v', (eventually (upTo x.b) x.e).On M σ.toRead v i → (eventually (upTo x.b) x.e).On M σ.toRead v' i :=
        fun v v' => sat_fvL (by simp [eventually, Efc.Pol.aggOk, (hT x hx).1.2]) (by simp [eventually, fvL, (hT x hx).1.1])
      exact ⟨this _ _, this _ _⟩
  · cases h

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {bs}, l.mapM f = some bs →
    (∀ a ∈ l, ∃ b ∈ bs, f a = some b) ∧ ∀ b ∈ bs, ∃ a ∈ l, f a = some b
  | [], bs, h => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; simp
  | a :: l, bs, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨b, h1, bs, h2, rfl⟩ := h
      obtain ⟨h3, h4⟩ := mapM_some h2
      simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
      exact ⟨⟨.inl h1, fun a ha => .inr (h3 a ha)⟩, .inl h1, fun b hb => .inr (h4 b hb)⟩

theorem forms_sat {evs can n φ φ'} (h : Efc.Pol.forms evs can n φ = some φ') {σ : Trace} (hσ : Named evs σ) : φ.frees = ∅ ∧ ∀ v i, φ'.On M σ.toRead v i → φ.On M σ.toRead v i := by
  unfold Efc.Pol.forms at h
  simp only at h
  split at h
  · cases h
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at hc
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun x hx => by simpa [hc.2] using mem_fvL.2 hx, fun v i g => ?_⟩
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨fs, h1, h2⟩ := h
  obtain ⟨T, hT, ht⟩ := cases_true (M := M) σ i v (Efc.Pol.parts can [] (some true) φ).eraseDups
  have hall := mapM_some h1
  obtain ⟨f, hf, hfT⟩ := hall.1 T hT
  refine form1_sat hfT hσ v i ht ?_
  have hf := List.mem_eraseDups.2 hf
  split at h2
  · rename_i f' he
    split at h2 <;> cases h2
    rw [he, List.mem_singleton] at hf
    subst hf; exact sat_prune.1 g
  · rename_i f' fs' _ he
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h2
    obtain ⟨gs, h3, rfl⟩ := h2
    have hg : ∀ f ∈ f' :: gs, f.On M σ.toRead v i := fun f hf => sat_prune.1 (sat_conj (show (Efc.Pol.conj _).On M σ.toRead v i from g) _ (List.mem_map_of_mem hf))
    rw [he] at hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hg _ (by simp)
    · exact allApart_sat hσ h3 (fun f h => hg f (by simp [h])) f hf
  · cases h2

/-- **If the new policy holds at every time-point, the old one does**, on a trace with events of the signature, `tp`, `ts` and `tick`. -/
theorem sharpen_holds {can n φ φ'} (h : Efc.Pol.sharpen can n φ = some φ') {σ : Trace}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) : φ.fv = ∅ ∧ ((∀ v i, φ'.sat M σ v i) → ∀ v i, φ.sat M σ v i) := by
  unfold Efc.Pol.sharpen at h
  split at h
  · rename_i hint φ
    obtain ⟨φ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h2, h3⟩ := forms_sat (M := M) h1 hσ
    refine ⟨by rw [fv_frees]; simpa [ops] using h2, fun g v i ⟨j, _, _, h5, _⟩ => h5 (h3 v j ?_)⟩
    by_contra hc
    exact g v j ⟨j, le_rfl, by simp [Membership.mem], hc, fun _ _ _ => trivial⟩
  · obtain ⟨h2, h3⟩ := forms_sat (M := M) h hσ
    exact ⟨h2, fun g v i => h3 v i (g v i)⟩

end EnfflashVerified.Sharpen
#print axioms EnfflashVerified.Sharpen.sharpen_holds
