/-
  **`pushInst` keeps the meaning** (`formula_pushInst`): it changes only the instances of `pred'`,
  which the translation ignores (it reads `pred' r ts b` as `r(ts)`).
-/
import Proof.Front.Pass

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [Efc.VarLike ν] {N : Names ν V}

mutual
theorem formula_pushInst : ∀ (f : Efc.F ν Unit), formula (S := S) N (Efc.pushInst f) = formula N f
  | .mk f () => form_pushInst f

theorem form_pushInst : ∀ (f : Efc.Form ν Unit), form (S := S) N (Efc.pushInstForm f) = form N f
  | .TT | .FF | .eqConst .. | .pred .. | .pred' .. => by simp [Efc.pushInstForm, form]
  | .flet .. | .flet' .. | .agg .. | .top .. | .neg .. | .imp .. | .exists .. | .forall ..
  | .prev .. | .next .. | .once .. | .eventually .. | .historically .. | .always .. | .since ..
  | .until .. | .type .. | .label .. => by
    simp only [Efc.pushInstForm, form, formula_pushInst]
  | .and _ fs => by simp only [Efc.pushInstForm, form]; exact conj_pushInst fs
  | .or _ fs => by simp only [Efc.pushInstForm, form]; exact disj_pushInst fs

theorem conj_pushInst : ∀ (fs : List (Efc.F ν Unit)), conj (S := S) N (Efc.pushInstList fs) = conj N fs
  | [] => rfl
  | [f] => by simp only [Efc.pushInstList, conj]; exact formula_pushInst f
  | f :: g :: fs => by
    have := conj_pushInst (g :: fs)
    simp only [Efc.pushInstList] at this ⊢
    simp only [conj, formula_pushInst, this]

theorem disj_pushInst : ∀ (fs : List (Efc.F ν Unit)), disj (S := S) N (Efc.pushInstList fs) = disj N fs
  | [] => rfl
  | [f] => by simp only [Efc.pushInstList, disj]; exact formula_pushInst f
  | f :: g :: fs => by
    have := disj_pushInst (g :: fs)
    simp only [Efc.pushInstList] at this ⊢
    simp only [disj, formula_pushInst, this]
end

end EnfflashVerified.Front
