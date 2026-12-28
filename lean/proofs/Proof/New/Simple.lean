import Proof.New.SharpenPol
import Efc.Simple

/-! # `simple` keeps the meaning (`simple_sat`) -/
namespace EnfflashVerified.Simple
open Draft.Formula Efc.Pol EnfflashVerified.Sharpen
variable {M : Meaning} {σ : Read} {v : String → Value} {i : ℕ}

theorem con_sat : ∀ {φ : MFOTL} {b}, con φ = some b → ∀ {σ v i}, φ.On M σ v i ↔ b = true := by
  intro φ b h σ v i
  unfold con at h
  split at h <;> cases h <;> simp [ops]

theorem cst_sat {b} : (cst b).On M σ v i ↔ b = true := by cases b <;> simp [cst, tt, ff, bot, ops]

theorem tt_sat : tt.On M σ v i ↔ True := cst_sat (b := true) |>.trans (by simp)
theorem ff_sat : ff.On M σ v i ↔ False := cst_sat (b := false) |>.trans (by simp)

/-- `h`: what `φ` means if `x` does not matter in `ψ`. -/
theorem quant_sat {x ψ φ} (h : (∀ d, ψ.On M σ (Function.update v x d) i ↔ ψ.On M σ v i) → (φ.On M σ v i ↔ ψ.On M σ v i)) :
    (quant x ψ φ).On M σ v i ↔ φ.On M σ v i := by
  unfold quant
  split
  · rename_i b hb
    exact cst_sat.trans ((con_sat hb).symm.trans (h fun d => (con_sat hb).trans (con_sat hb).symm).symm)
  · split
    · exact Iff.rfl
    · rename_i hc
      simp only [Bool.or_eq_true, List.contains_iff_mem, not_or, Bool.not_eq_true', Bool.not_eq_false] at hc
      have e : ∀ d, ∀ z ∈ fvL ψ, Function.update v x d z = v z := fun d z hz =>
        Function.update_of_ne (show z ≠ x from fun e => hc.1 (by rw [← e]; exact hz)) _ _
      exact (h fun d => ⟨sat_fvL hc.2 (e d), sat_fvL hc.2 fun z hz => (e d z hz).symm⟩).symm

/-- `AND` (`p`), `OR` of `φs` -/
def Junct (M : Meaning) (σ : Read) (v : String → Value) (i : ℕ) (p : Bool) (φs : List MFOTL) : Prop :=
  if p then ∀ φ ∈ φs, φ.On M σ v i else ∃ φ ∈ φs, φ.On M σ v i

theorem ands_sat : ∀ {φ : MFOTL}, Junct M σ v i true (ands φ) ↔ φ.On M σ v i := by
  intro φ
  fun_induction ands φ with
  | case1 φ ψ ih =>
    simp only [Junct, if_true] at ih ⊢
    rw [List.forall_mem_cons, ih]; exact Iff.rfl
  | case2 => simp [Junct]

theorem ors_sat : ∀ {φ : MFOTL}, Junct M σ v i false (ors φ) ↔ φ.On M σ v i := by
  intro φ
  fun_induction ors φ with
  | case1 φ ψ ih =>
    simp only [Junct, Bool.false_eq_true, if_false] at ih ⊢
    rw [List.exists_mem_cons_iff, ih]; simp only [ops]; tauto
  | case2 => simp [Junct]

theorem conj_sat : ∀ {φs : List MFOTL}, (conj φs).On M σ v i ↔ ∀ φ ∈ φs, φ.On M σ v i
  | [] => by simp [conj, ops]
  | [φ] => by simp [conj]
  | φ :: ψ :: φs => by rw [List.forall_mem_cons]; exact and_congr Iff.rfl (conj_sat (φs := ψ :: φs))

theorem disj_sat : ∀ {φs : List MFOTL}, (disj φs).On M σ v i ↔ ∃ φ ∈ φs, φ.On M σ v i
  | [] => by simp [disj, bot, ops]
  | [φ] => by simp [disj]
  | φ :: ψ :: φs => by
      rw [List.exists_mem_cons_iff, ← disj_sat (φs := ψ :: φs)]
      simp only [disj, Draft.Formula.or, ops]; tauto

theorem join_sat {p φs} : (join p φs).On M σ v i ↔ Junct M σ v i p φs := by
  unfold join
  split
  · rw [cst_sat]; cases p <;> simp [Junct]
  · cases p <;> simp [Junct]
  · cases p
    · simpa [Junct, ops] using disj_sat
    · simpa [Junct, ops] using conj_sat

theorem junct_sat {p n φs φ} (h : φ.On M σ v i ↔ Junct M σ v i p φs) : (junct p n φs φ).On M σ v i ↔ φ.On M σ v i := by
  unfold junct
  split
  · rename_i hc
    obtain ⟨χ, h1, h2⟩ := List.any_eq_true.1 hc
    have h3 := con_sat (M := M) (by simpa using h2) (σ := σ) (v := v) (i := i)
    rw [cst_sat, h]
    cases p
    · simp only [Junct, Bool.not_false, Bool.false_eq_true, if_false, true_iff]; exact ⟨χ, h1, h3.2 rfl⟩
    · simp only [Junct, Bool.not_true, Bool.false_eq_true, if_true, false_iff]; exact fun g => by simpa using h3.1 (g χ h1)
  dsimp only
  split
  · rw [join_sat, h]
    have key : ∀ χ ∈ φs, χ ∉ φs.filter (con · != some p) → (χ.On M σ v i ↔ p = true) := fun χ h1 h2 =>
      con_sat (by simpa [h1] using h2)
    have sub : ∀ χ ∈ φs.filter (con · != some p), χ ∈ φs := fun χ h1 => (List.mem_filter.1 h1).1
    cases p
    · simp only [Junct, Bool.false_eq_true, if_false]
      exact ⟨fun ⟨χ, h1, h2⟩ => ⟨χ, sub χ h1, h2⟩, fun ⟨χ, h1, h2⟩ => ⟨χ, by_contra fun h3 => by simpa using (key χ h1 h3).1 h2, h2⟩⟩
    · simp only [Junct, if_true]
      exact ⟨fun g χ h1 => by_contra fun h2 => h2 ((key χ h1 fun h3 => h2 (g χ h3)).2 rfl), fun g χ h1 => g χ (sub χ h1)⟩
  · exact Iff.rfl

theorem impl_sat {a b φ} (h : φ.On M σ v i ↔ (a.On M σ v i → b.On M σ v i)) : (impl a b φ).On M σ v i ↔ φ.On M σ v i := by
  unfold impl
  split
  · rename_i ha; simp [tt_sat, h, con_sat (M := M) ha]
  · rename_i hb _; simp [tt_sat, h, con_sat (M := M) hb]
  · rename_i ha _; simp [h, con_sat (M := M) ha]
  · rename_i hb _ _; simp [h, con_sat (M := M) hb, nt, ops]
  · exact Iff.rfl

theorem zero_mem {I : Interval} (h : I.lo = 0) : 0 ∈ I := ⟨h.le, fun _ _ => Nat.zero_le _⟩

/-- `ha`, `hn`, `h0`: what `φ` means if `ψ` never holds, if it holds now and `0 ∈ I`, and if `a` never holds. -/
theorem span_sat {I : Interval} {a ψ φ} (hn : (∀ v j, ¬ ψ.On M σ v j) → ¬ φ.On M σ v i)
    (h0 : I.lo = 0 → ψ.On M σ v i → φ.On M σ v i)
    (ha : (∀ v j, ¬ a.On M σ v j) → φ.On M σ v i → I.lo = 0 ∧ ψ.On M σ v i) :
    (span I a ψ φ).On M σ v i ↔ φ.On M σ v i := by
  unfold span
  split
  · rename_i h
    exact ff_sat.trans ⟨False.elim, hn fun v j g => by simpa using (con_sat h).1 g⟩
  · rename_i h
    split
    · rename_i hz
      exact tt_sat.trans ⟨fun _ => h0 (by simpa using hz) ((con_sat h).2 rfl), fun _ => trivial⟩
    · exact Iff.rfl
  · rename_i h
    have hf := ha fun v j g => by simpa using (con_sat h).1 g
    split
    · rename_i hz
      exact ⟨h0 (by simpa using hz), fun g => (hf g).2⟩
    · rename_i hz
      exact ff_sat.trans ⟨False.elim, fun g => hz (by simpa using (hf g).1)⟩
  · exact Iff.rfl

theorem every_sat {I : Interval} {ψ φ} (h1 : (∀ v j, ψ.On M σ v j) → φ.On M σ v i)
    (h0 : I.lo = 0 → φ.On M σ v i → ψ.On M σ v i) : (every I ψ φ).On M σ v i ↔ φ.On M σ v i := by
  unfold every
  split
  · rename_i h
    exact tt_sat.trans ⟨fun _ => h1 fun v j => (con_sat h).2 rfl, fun _ => trivial⟩
  · rename_i h
    split
    · rename_i hz
      exact ff_sat.trans ⟨False.elim, fun g => by simpa using (con_sat h).1 (h0 (by simpa using hz) g)⟩
    · exact Iff.rfl
  · exact Iff.rfl

theorem tidy_sat (h : String) (φ : MFOTL) : (tidy h φ).On M σ v i ↔ φ.On M σ v i := by
  unfold tidy
  split
  · exact quant_sat fun g => ⟨fun ⟨d, k⟩ => (g d).1 k, fun k => ⟨v h, (g _).2 k⟩⟩
  · exact quant_sat fun g => ⟨fun k => by_contra fun hn => k ⟨v h, fun k => hn ((g _).1 k)⟩, fun k ⟨d, hn⟩ => hn ((g d).2 k)⟩
  · rename_i a b
    refine junct_sat (φ := .note h (.and a b)) ?_
    have := ands_sat (M := M) (σ := σ) (v := v) (i := i) (φ := b)
    simp only [Junct, if_true] at this ⊢
    rw [List.forall_mem_cons, this]; exact Iff.rfl
  · rename_i a b
    refine junct_sat (φ := .note h (.neg (.and (.neg a) (.neg b)))) ?_
    have := ors_sat (M := M) (σ := σ) (v := v) (i := i) (φ := b)
    simp only [Junct, Bool.false_eq_true, if_false] at this ⊢
    rw [List.exists_mem_cons_iff, this]; simp only [ops]; tauto
  · refine impl_sat ?_
    simp only [ops]; tauto
  · refine every_sat (fun g ⟨j, _, _, k, _⟩ => k (g v j)) fun hz g => by_contra fun k => g ⟨i, le_rfl, ?_, k, fun _ _ _ => trivial⟩
    rw [Nat.sub_self]; exact zero_mem hz
  · refine every_sat (fun g ⟨j, _, _, k, _⟩ => k (g v j)) fun hz g => by_contra fun k => g ⟨i, le_rfl, ?_, k, fun _ _ _ => trivial⟩
    rw [Nat.sub_self]; exact zero_mem hz
  · split
    · rename_i b hb
      rw [cst_sat]; simp only [ops, con_sat (M := M) hb]; cases b <;> simp
    · exact Iff.rfl
  · split
    · rename_i hc
      exact ff_sat.trans ⟨False.elim, fun ⟨_, k, _⟩ => absurd ((con_sat (by simpa using hc)).1 k) Bool.false_ne_true⟩
    · exact Iff.rfl
  · split
    · rename_i hc
      exact ff_sat.trans ⟨False.elim, fun ⟨k, _⟩ => absurd ((con_sat (by simpa using hc)).1 k) Bool.false_ne_true⟩
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
      exact tt_sat.trans ⟨fun _ => ⟨(con_sat hc.1.1).2 rfl, by simp [Membership.mem, hc.1.2, hc.2]⟩, fun _ => trivial⟩
    · exact Iff.rfl
  · refine span_sat (fun g ⟨j, _, _, k, _⟩ => g v j k)
      (fun hz k => ⟨i, le_rfl, by rw [Nat.sub_self]; exact zero_mem hz, k, fun _ h1 h2 => absurd h1 (Nat.not_lt.2 h2)⟩) ?_
    rintro g ⟨j, h1, h2, h3, h4⟩
    rcases Nat.lt_or_ge j i with h5 | h5
    · exact absurd (h4 i h5 le_rfl) (g v i)
    · obtain rfl := le_antisymm h1 h5
      exact ⟨Nat.le_zero.1 (by simpa using h2.1), h3⟩
  · refine span_sat (fun g ⟨j, _, _, k, _⟩ => g v j k)
      (fun hz k => ⟨i, le_rfl, by rw [Nat.sub_self]; exact zero_mem hz, k, fun _ h1 h2 => absurd h2 (Nat.not_lt.2 h1)⟩) ?_
    rintro g ⟨j, h1, h2, h3, h4⟩
    rcases Nat.lt_or_ge i j with h5 | h5
    · exact absurd (h4 i le_rfl h5) (g v i)
    · obtain rfl := le_antisymm h5 h1
      exact ⟨Nat.le_zero.1 (by simpa using h2.1), h3⟩
  · split
    · rename_i b hb
      exact cst_sat.trans (on_letin.trans (con_sat (M := M) hb)).symm
    · exact Iff.rfl
  · split
    · rename_i b hb
      exact cst_sat.trans (con_sat (M := M) hb).symm
    · exact Iff.rfl

theorem tidyAll_sat : ∀ {φ : MFOTL} {σ v i}, (tidyAll φ).On M σ v i ↔ φ.On M σ v i
  | .top, _, _, _ | .pred .., _, _, _ | .eq .., _, _, _ | .agg .., _, _, _ => Iff.rfl
  | .note h φ, _, _, _ => (tidy_sat h _).trans (tidyAll_sat (φ := φ))
  | .neg φ, _, _, _ => not_congr (tidyAll_sat (φ := φ))
  | .ex _ φ, _, _, _ => exists_congr fun _ => tidyAll_sat (φ := φ)
  | .prev _ φ, _, _, _ => and_congr Iff.rfl (and_congr (tidyAll_sat (φ := φ)) Iff.rfl)
  | .next _ φ, _, _, _ => and_congr (tidyAll_sat (φ := φ)) Iff.rfl
  | .and φ ψ, _, _, _ => and_congr (tidyAll_sat (φ := φ)) (tidyAll_sat (φ := ψ))
  | .since _ φ ψ, _, _, _ | .«until» _ φ ψ, _, _, _ | .letin _ _ φ ψ, _, _, _ => by
      simp only [tidyAll, ops, tidyAll_sat (φ := φ), tidyAll_sat (φ := ψ)]

theorem simpleIn_sat {φ φ'} (h : simpleIn φ = some φ') {σ v i} : φ'.On M σ v i ↔ φ.On M σ v i := by
  unfold simpleIn at h
  dsimp only at h
  split at h
  · cases h
  · cases h; exact sat_prune.trans tidyAll_sat

/-- **The new policy means the same**, on every trace; and it is only made for a policy without free variables. -/
theorem simple_sat {φ φ' : MFOTL} (h : simple φ = some φ') : φ.fv = ∅ ∧ ∀ {M σ v i}, φ'.sat M σ v i ↔ φ.sat M σ v i := by
  unfold simple at h
  split at h
  · cases h
  rename_i hc
  have hc : fvL φ = [] := by simpa using hc
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun x hx => by simpa [hc] using mem_fvL.2 hx, fun {M σ v i} => sat_on.trans (Iff.trans ?_ sat_on.symm)⟩
  split at h
  · obtain ⟨ψ, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [ops, simpleIn_sat h1]
  · exact simpleIn_sat h
end EnfflashVerified.Simple
#print axioms EnfflashVerified.Simple.simple_sat
