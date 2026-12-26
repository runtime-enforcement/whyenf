/-
  **C1: a trigger implies the clause that the engine runs for it.** The chain: a trigger holds
  (`THolds`, the formula of the source) → its `.ef` clause holds (`triggerToClause_weaker`) →
  the clause with its binding lookups moved into guards holds (`guardFilterVariables_weaker`)
  → that clause holds in the order of the columns on the structure of the engine
  (`eholds_reord`) → the clause that the loader gives, lifted to the engine and read back,
  holds, with values for its wildcards (`clause_sem`).
-/
import Proof.Compiler.Order

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **An `.ef` clause implies the clause the engine runs for it.** -/
theorem eholds_loaded {σP σC : Str S.voc.toSignature} {c : EF.EClause}
    {params : List String} {reads rs : List Nat} {s t' sf : Load.St} {cc : Core.Clause}
    (hrun : Runs (Load.clause c params reads) s (cc, rs) t') (hok : Ok s) (hle : Le t' sf)
    (hoksf : Ok sf) (hA : Agree M sf) (hR : Reord M s.orders σP σC)
    {ec : enfflash_core.eval.Clause V} (hl : liftClause cc = some ec)
    {v : Val S.voc} {i : ℕ} (hs : EHolds M σP v i c) :
    ∃ v', (∀ y : U32, y.val < sf.fresh → v' y = v y) ∧ (Mean.clauseF (clauseBack S ec)).sat σC v' i := by
  have h2 := guardFilterVariables_weaker M params hs
  obtain ⟨hks, hg, hf⟩ := clause_is hrun hok hle
  have h3 := eholds_reord hR hg hf h2
  exact clause_sem hA hoksf hks hg hf hl h3

theorem trigger_loaded (hC : Compat M N) {σP σC : Str S.voc.toSignature} (hσ : CmpOk M N σP)
    {t : Efc.Enf.Trigger} {c : EF.EClause} (ht : EF.triggerToClause t = .ok c)
    {params : List String} {reads rs : List Nat} {s t' sf : Load.St} {cc : Core.Clause}
    (hrun : Runs (Load.clause c params reads) s (cc, rs) t') (hok : Ok s) (hle : Le t' sf)
    (hoksf : Ok sf) (hA : Agree M sf) (hR : Reord M s.orders σP σC)
    {ec : enfflash_core.eval.Clause V} (hl : liftClause cc = some ec)
    {v : Val S.voc} {i : ℕ} (hs : THolds N σP v i t) :
    ∃ v', (∀ y : U32, y.val < sf.fresh → v' y = v y) ∧ (Mean.clauseF (clauseBack S ec)).sat σC v' i := by
  exact eholds_loaded hrun hok hle hoksf hA hR hl (triggerToClause_weaker hC hσ ht v i hs)

end EnfflashVerified
