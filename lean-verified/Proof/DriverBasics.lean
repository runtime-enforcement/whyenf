/-
  Basic facts for the driver loop (`Spec/Driver.lean`): what `vecOf`, `u64Of`, `rows` return,
  Algorithm 1's inner loop over consecutive ranges, and the driver's `now`.
-/
import Spec.Verified
import Paper.Proof.Enforcer

namespace EnfflashVerified
open Paper Paper.Enforcer Aeneas Aeneas.Std enfflash_core enfflash_core.engine EnfflashCore

theorem ret_vecOf {α : Type} (xs : List α) : Ret (vecOf xs) fun v => v.val = xs := by
  unfold vecOf
  split
  · exact ret_ok.2 (by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse])
  · exact ret_fail

theorem ret_u64Of (n : ℕ) : Ret (u64Of n) fun u => u.val = n := by
  unfold u64Of u64
  split
  · simp only [Result.ofOption]; exact ret_ok.2 (by simp)
  · simp only [Result.ofOption]; exact ret_fail

theorem ret_rows {R : Type} {I : coll.Tuple R V} {cells : R → List V} (hR : Rowlike I cells) :
    ∀ xs : List (U32 × List V), Ret (rows I xs) fun rs => rs.map (fun y => (y.1, cells y.2)) = xs
  | [] => ret_ok.2 rfl
  | x :: xs => by
    unfold rows
    refine (ret_vecOf x.2).bind fun v hv => ?_
    obtain ⟨r, hr, hc⟩ := hR.make v
    rw [hr]
    refine rgo rfl ?_
    refine (ret_rows hR xs).bind fun rs hrs => ret_ok.2 ?_
    simp [hc, hv, hrs]

/-! ### Algorithm 1's inner loop -/

section
variable {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup)

theorem proLoop_append (xs ys : List ℕ) (st : E.𝒮 × Trace Sig) :
    E.proLoop (xs ++ ys) st = (E.proLoop xs st).bind (E.proLoop ys) := by
  induction xs generalizing st with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨s, σ⟩ := st
    simp only [List.cons_append, proLoop]
    split
    · exact ih _
    · rw [Option.bind_assoc]; congr 1; funext σ'; exact ih _

theorem range'_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    List.range' a (c - a) = List.range' a (b - a) ++ List.range' b (c - b) := by
  have : c - a = (b - a) + (c - b) := by omega
  rw [this, ← List.range'_append_1, show a + (b - a) = b by omega]

end

/-! ### The driver's `now` -/

theorem foldl_max_ge (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact (le_max_left a x).trans (ih _)

theorem nowAt_succ (inp : ℕ → TimePoint) (n : ℕ) : nowAt inp (n + 1) = max (nowAt inp n) (inp (n + 1)).ts := by
  simp [nowAt, List.range_succ, List.foldl_append]

theorem nowAt_zero (inp : ℕ → TimePoint) : nowAt inp 0 = (inp 0).ts := by
  simp [nowAt]

theorem nowAt_mono (inp : ℕ → TimePoint) {m n : ℕ} (h : m ≤ n) : nowAt inp m ≤ nowAt inp n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [nowAt_succ]; exact ih.trans (le_max_left _ _)

end EnfflashVerified
