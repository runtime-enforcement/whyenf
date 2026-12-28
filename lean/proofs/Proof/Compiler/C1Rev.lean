/-
  The converse of C1 for exact triggers: if the clause that the engine runs for an exact trigger
  holds, so does the trigger (`loaded_trigger_exact`).
-/
import Proof.Compiler.Rev
import Proof.Compiler.Exact

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

theorem loaded_trigger_exact (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    {t : Efc.Enf.Trigger} {c : EF.EClause} (ht : EF.triggerToClause t = .ok c)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φ : UFormula S.voc} (hφ : formula N t.filter = some φ)
    {params : List String} {reads rs : List Nat} {s t' sf : Load.St} {cc : Core.Clause}
    (hrun : Runs (Load.clause c params reads) s (cc, rs) t') (hok : Ok s) (hle : Le t' sf)
    (hA : Agree M sf) (hR : Reord M s.orders σP σC)
    {ec : enfflash_core.eval.Clause V} (hl : liftClause cc = some ec)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hs : (Mean.clauseF (clauseBack S ec)).sat σC v i) :
    THolds N σP v i t := by
  obtain ⟨_, hg, hf⟩ := clause_is hrun hok hle
  have h1 := clause_sem_rev hA hg hf hl hs
  have h2 := eholds_reord_rev hR hg hf h1
  have h3 := guardFilterVariables_stronger M params h2
  exact triggerToClause_exact hC hσ ht hwf hex hφ v i h3

end EnfflashVerified
