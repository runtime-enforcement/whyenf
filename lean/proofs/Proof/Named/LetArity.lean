/-
  **The lets of the formula have their arities** (`let_arity`), from the check `Sizes.letArity`.
-/
import Proof.ArityOf

namespace EnfflashVerified
open Efc Aeneas Aeneas.Std EnfflashCore

theorem mem_of_lookup : ∀ {L : List (ℕ × ℕ)} {p a : ℕ}, L.lookup p = some a → (p, a) ∈ L
  | [], _, _, h => by cases h
  | (q, b) :: L, p, a, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hq; cases h
      rw [show p = q by simpa using hq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem let_arity {V : Type} [Vals V] {sg : Sig} {f0 : TyFormula} {o : Fragment.Out} (I : Interp V)
    (hok : Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf = true)
    (h : Sizes.letArity sg f0 o.sf o.l o.pg o.tnf' o.lf = true) (ops : List Core.Operator) :
    ∀ q ∈ F.letArs f0, (semOf sg f0 o I).ι ((strNames (fragNames (V := V) sg f0 o) ops).ev q.1) = q.2 := by
  intro q hq
  unfold Sizes.letArity at h
  have h' := List.all_eq_true.1 h q hq
  simp only [beq_iff_eq] at h'
  have hm : (Arity.evNum sg f0 o.sf o.pg o.tnf' q.1, q.2) ∈ Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf := mem_of_lookup h'
  show Arity.of _ _ _ _ _ _ _ _ = _
  rw [ev_num, toU32_val (claim_lt hok hm)]; exact of_claim hok hm

end EnfflashVerified
