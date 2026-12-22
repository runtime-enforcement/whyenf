/-
  The obligation guard (`obl_guard`): the rule that causes the obligation `Cau_x(ts)` now is
  guarded by `¬x(ts)`; where the guard fails, `x(ts)` holds, so `Cau_x(ts)` holds on the
  structure with the virtual obligation events (`withObl`).
-/
import Proof.Compiler.Trigger
import Proof.Logic.WithObl

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic

theorem foldl_app : ∀ (b : List String) (acc : String),
    List.foldl (fun r s => r ++ s) acc b = acc ++ List.foldl (fun r s => r ++ s) "" b
  | [], acc => by simp
  | s :: b, acc => by
    simp only [List.foldl_cons]
    rw [foldl_app b (acc ++ s), foldl_app b ("" ++ s), String.empty_append, String.append_assoc]

theorem join_append (a b : List String) : String.join (a ++ b) = String.join a ++ String.join b := by
  simp only [String.join, List.foldl_append]
  exact foldl_app b _

theorem san_append (a b : String) : EF.san (a ++ b) = EF.san a ++ EF.san b := by
  unfold EF.san
  rw [String.toList_append, List.map_append, join_append]

theorem san_cau (x : String) : EF.san ("Cau_" ++ x) = "Cau_" ++ EF.san x := by
  rw [san_append]; rfl

theorem drop_cau (y : String) : EF.dropPrefix ("Cau_" ++ y) 4 = y := by
  unfold EF.dropPrefix
  rw [String.toList_append]
  simp

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **Where the guard of an obligation fails, the obligation holds on `withObl σ Γ`.** -/
theorem obl_guard (hC : Compat M N) {σ : Str S.voc.toSignature} {Γ : Set (Obl S.voc)} {x : String}
    (hΓ : (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ) (har : S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (ts : List Enf.TT) {w : Val S.voc} {i : ℕ}
    (h : ¬ (feF M (.not (.lookup (EF.dropPrefix (EF.san ("Cau_" ++ x)) 4) (ts.map EF.termToEf)))).sat σ w i) :
    Signed .plus (N.ev ("Cau_" ++ x)) (terms N ts) (withObl σ Γ) w i := by
  rw [san_cau, drop_cau] at h
  simp only [feF, UFormula.sat, not_not] at h
  rw [hC.rel, teTs_map hC] at h
  exact withObl_plus hΓ har h

end EnfflashVerified
