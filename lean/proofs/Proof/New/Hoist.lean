import Proof.New.LetMore
import Efc.Hoist

/-! # `spread` keeps the meaning (`spread_sat`) -/
namespace EnfflashVerified.Hoist
open Draft.Formula Efc.Pol EnfflashVerified.Sharpen EnfflashVerified.Pull EnfflashVerified.LetMore
variable {M : Meaning}

theorem isOne_eq {c : EnfflashVerified.Const} (h : isOne c = true) : c = .Int 1 := by
  unfold isOne at h; split at h <;> [rfl; cases h]

theorem imply_sat {ε : MFOTL} (hε : aggOk ε = true) (φ : MFOTL) :
    ∀ {σ v j}, (imply ε φ).On M σ v j ↔ (ε.On M σ v j → φ.On M σ v j) := by
  fun_induction imply ε φ <;> intro σ v j
  · next h x φ hc ih =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
    have key : ∀ d, ε.On M σ (Function.update v x d) j ↔ ε.On M σ v j := fun d =>
      have hv : ∀ z ∈ fvL ε, Function.update v x d z = v z := fun z hz => Function.update_of_ne (by rintro rfl; exact hc.2 hz) _ _
      ⟨sat_fvL hε hv, sat_fvL hε fun z hz => (hv z hz).symm⟩
    simp only [ops, ih, key]
    push_neg
    exact ⟨fun h h1 d => h d h1, fun h d h1 => h h1 d⟩
  all_goals simp only [ops]; tauto

theorem turn_sat (hM : M.Ok) (p : Bool) (φ : MFOTL) : ∀ {σ v j}, (turn p φ).On M σ v j ↔ φ.On M σ v j := by
  fun_induction turn p φ <;> intro σ v j <;> try (simp only [ops, *]; done)
  next p h y k q g z t c φ hc ih =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
    obtain ⟨⟨⟨⟨-, rfl⟩, rfl⟩, h1⟩, ht⟩ := hc
    obtain rfl := isOne_eq h1
    have ht' : z ∉ t.frees := fun h => ht (mem_varsL.2 h)
    simp only [on_note, on_neg, on_ex, on_and, imply_sat (ε := .note _ (.eq _ _)) rfl, ih, eq_sat hM, value_var, Function.update_self, value_upd ht']
    simp

theorem exAll_sat {xs φ σ v j} : (exAll (xs, φ)).On M σ v j ↔ Case.Sat M σ v j (xs, [φ]) := by
  induction xs generalizing v with
  | nil => exact Case.one.symm
  | cons x xs ih => exact (exists_congr fun d => ih).trans (Case.cons (c := (xs, [φ]))).symm

theorem up_sat (b : Bool) (φ : MFOTL) : ∀ {σ v j}, (exAll (up b φ)).On M σ v j ↔ φ.On M σ v j := by
  have h0 : ∀ {φ σ v j}, (exAll ([], φ)).On M σ v j ↔ φ.On M σ v j := Iff.rfl
  have hn : ∀ {xs h φ σ v j}, (exAll (xs, .note h φ)).On M σ v j ↔ (exAll (xs, φ)).On M σ v j := by
    intro xs h φ σ v j; simp only [exAll_sat, Case.Sat, List.mem_singleton, forall_eq, on_note]
  fun_induction up b φ <;> intro σ v j <;> try (simp only [h0, hn, ops, *]; done)
  case case1 ih => exact exists_congr fun d => ih
  case case2 ih => exact exists_congr fun d => ih
  case case3 p ih => exact hn.trans ih
  case case5 p q hc ih2 ih1 => exact and_congr ih2 ih1
  case case4 b φ ψ p q hc ih2 ih1 =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.contains_eq_mem, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨-, ho⟩, h1⟩, h2⟩ := hc
    have := Case.pair (M := M) (σ := σ) (v := v) (i := j) (a := (p.1, [p.2])) (b := (q.1, [q.2])) (by simpa using ho)
      (fun x hx φ hφ hf => by rw [List.mem_singleton.1 hφ] at hf; exact h1 x hf hx)
      (fun x hx φ hφ hf => by rw [List.mem_singleton.1 hφ] at hf; exact h2 x hf hx)
    have h2 : (Draft.Formula.and φ ψ).On M σ v j ↔ (exAll p).On M σ v j ∧ (exAll q).On M σ v j :=
      and_congr ih2.symm ih1.symm
    rw [h2, ← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q)]
    simp only [exAll_sat]
    refine Iff.trans ?_ this
    simp [Case.Sat, ops]

theorem hoist_sat {φ : MFOTL} {σ v j} : (hoist φ).On M σ v j ↔ φ.On M σ v j := (up_sat _ _).trans uniq_sat

/-- **`spread` keeps the meaning.** -/
theorem spread_sat (hM : M.Ok) {φ φ' : MFOTL} (h : spread φ = some φ') {σ v j} : φ'.On M σ v j ↔ φ.On M σ v j := by
  unfold spread at h
  split at h <;> [skip; cases h]
  dsimp only at h
  split at h <;> cases h
  exact hoist_sat.trans (turn_sat hM _ _)
end EnfflashVerified.Hoist
