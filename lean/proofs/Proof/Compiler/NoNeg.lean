/-
  Without negative switches (`noNegSwitch`, a strict check of the compiler) the renaming of
  predicates is the identity (`fix_id`), and `Hyp` asks only for the obligations of the lets
  (`hyp_noNeg`), with any `P`.
-/
import Proof.Compiler.Replay2

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

theorem amap_find_mem {α : Type} {m : AMap α} {k : String} {a : α} (h : AMap.find m k = some a) :
    (k, a) ∈ m := by
  unfold AMap.find at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hp
  have hk := List.find?_some hp
  obtain ⟨k', a'⟩ := p
  simp only [beq_iff_eq] at hk
  subst hk; exact hm

theorem fix_id {m : Enf.LetMap} (h : m.all (fun x => x.2.switchNeg.isNone) = true) (b : Bool) (e : String) :
    Enf.fixPredicateNames m b e = e := by
  cases hf : AMap.find m e with
  | none => simp only [Enf.fixPredicateNames, hf]
  | some ld =>
    have := List.all_eq_true.1 h _ (amap_find_mem hf)
    simp only [Option.isNone_iff_eq_none] at this
    obtain ⟨_, _, _, _, _, _, sn, _⟩ := ld
    simp only at this
    subst this
    simp only [Enf.fixPredicateNames, hf]

variable {V : Type} {S : EnfflashCore.Sem V}

/-- **`Hyp` without negative switches**: the obligations of the lets of `m`, for any `P`. -/
theorem hyp_noNeg {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {N : Names Efc.TVar V}
    {m : Enf.LetMap} (hN : DomOk N) (h : m.all (fun x => x.2.switchNeg.isNone) = true)
    (hC : ∀ (e : String) df, AMap.find m e = some df → (N.ev e, N.ev s!"Cau_{e}", Sign.plus) ∈ Γ)
    (hS : ∀ (e : String) df, AMap.find m e = some df → (N.ev e, N.ev s!"Sup_{e}", Sign.minus) ∈ Γ) :
    Hyp P Γ N m where
  dom := hN
  ren σ _ := by
    intro r ts w i
    simp only [fix_id h]
    exact ⟨id, id⟩
  letC := hC
  letS := hS
  fixCau e b := fix_id h b _
  fixSup e b := fix_id h b _
  fixIdem b e := by simp only [fix_id h]

end EnfflashVerified
