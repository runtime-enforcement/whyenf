/-
  The trigger condition of `Covered` for a clause of the logic (`clause_trigger`): where its
  trigger holds on `S'`, either its effect holds already (the obligation guard of the rule fails,
  so the let of the obligation holds) or the clause of the engine's rule holds on the run, under
  a valuation that covers what the rule binds and keeps the effect.
-/
import Proof.Compiler.ArgVars
import Proof.Compiler.FilterLet
import Proof.Compiler.Agg

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

theorem clause_trigger (hC : Compat M N) {σ S' σP σC : Str S.voc.toSignature} (hσ : CmpOk M N σ)
    {P : Str S.voc.toSignature → Prop} (hP : P S') {ctx : Enf.Ctx} {m : Enf.LetMap}
    {c : LClause S.voc} {cl : Enf.Clause} {e : Enf.Effect} (hcorr : Corr P N ctx m c cl e)
    (htrans : ∀ τ : UFormula S.voc, formula N (EF.triggerFormula cl.trigger) = some τ →
      ∀ w i, τ.sat S' w i → τ.sat σ w i)
    {trig : EF.EClause} (ht : EF.triggerToClause cl.trigger = .ok trig)
    {labelOf : String → Option String} {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r)
    (known : List String) {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r) r')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC r'.trigger ec fr)
    (hS : ∀ i, SameAt M σ σP i (EF.clauseNames r'.trigger)) (dl : ℕ → ℕ) {Vs : Set U32}
    (hcov : ∀ v i, (Mean.clauseF (clauseBack S ec)).sat σC v i → v.Covers Vs)
    (hstart : ∀ w i, (EF.Effect.held e).any (·.marker) = true → GPHolds M σ w i (EF.outTp "_start"))
    (hobl : ∀ w i, (r.action == .cause && EF.isPrefix r.event "Cau_") = true →
      (r.delay.isSome || r.tpOffset.isSome) = false → known.contains (EF.dropPrefix r.event 4) = true →
      ¬ (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i → c.eff.Holds S' dl w i)
    (E' : Val S.voc → ℕ → Prop)
    (hkeep : ∀ w w' i, (∀ x ∈ ruleOut (EF.guardObligation known r), (M.var x).val < fr → w' (M.var x) = w (M.var x)) →
      E' w' i → c.eff.Holds S' dl w i) :
    ∀ w i, w.Covers c.vars → c.trig.sat S' w i →
      c.eff.Holds S' dl w i ∨ ∃ w' : Val S.voc, (E' w' i → c.eff.Holds S' dl w i) ∧
        w'.Covers Vs ∧ (Mean.clauseF (clauseBack S ec)).sat σC w' i := by
  intro w i _ htr
  obtain ⟨-, -, -, τ, hτ, -, hmon⟩ := hcorr
  have hτσ := htrans τ hτ w i (hmon S' hP w i htr)
  have hs := trigger_of_formula (S := S) hτ hτσ
  by_cases hg : (r.action == .cause && EF.isPrefix r.event "Cau_") = true ∧
      (r.delay.isSome || r.tpOffset.isSome) = false ∧ known.contains (EF.dropPrefix r.event 4) = true ∧
      ¬ (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i
  · exact .inl (hobl w i hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)
  · have hguard : (r.action == .cause && EF.isPrefix r.event "Cau_") = true →
        (r.delay.isSome || r.tpOffset.isSome) = false → known.contains (EF.dropPrefix r.event 4) = true →
        (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i := by
      intro h1 h2 h3; by_contra h4; exact hg ⟨h1, h2, h3, h4⟩
    obtain ⟨v', hv', hsat⟩ := rule_trigger_loaded hC hσ ht hr rfl known href hL hS hs (hstart w i) hguard
    exact .inr ⟨v', hkeep w v' i hv', hcov v' i hsat, hsat⟩

end EnfflashVerified
