/-
  C2, plain lets: if the trigger of a let holds under `v`, its definition's formula (`letF`,
  whose rows the let has, `Mean.let_meaning`) holds under `v` on the engine's structure.
-/
import Proof.Compiler.C1
import Proof.Compiler.Snow
import Proof.Compiler.SnowExactW
import Proof.Compiler.Defs

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **A let's trigger gives its definition's formula.** -/
theorem let_row (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {ex : Bool} {n n' : ℕ} {c : EF.EClause} (hsn : (snowC sg letMap ex t).run n = .ok (c, n'))
    (hB : n' ≤ B)
    {params : List String} {reads rs : List Nat} {s t' sf : Load.St} {cc : Core.Clause}
    (hrun : Runs (Load.clause c params reads) s (cc, rs) t') (hok : Ok s) (hle : Le t' sf)
    (hoksf : Ok sf) (hA : Agree M sf) (hR : Reord M s.orders σP σC)
    {ec : enfflash_core.eval.Clause V} (hl : liftClause cc = some ec)
    {xs : List U32} (hb : Mean.Binds (clauseBack S ec) xs)
    (hcols : ∀ y ∈ xs, (∃ x, Apart x ∧ y = N.var x) ∧ y.val < sf.fresh)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hs : THolds N σP v i t) :
    (Mean.letF (clauseBack S ec) xs).sat σC v i := by
  obtain ⟨v1, hv1, he⟩ := snowC_weaker hC hσ hF hsn hB v i hs
  obtain ⟨v', hv', hc⟩ := eholds_loaded hrun hok hle hoksf hA hR hl he
  refine Mean.clauseF_letF_binds hb hc fun y hy => ?_
  obtain ⟨⟨x, hx, rfl⟩, hlt⟩ := hcols _ hy
  rw [hv' _ hlt, hv1 x hx]

end EnfflashVerified
