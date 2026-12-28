/-
  The rules of a compiled program refine those `clauseRules` makes, if the rows of each let
  that compression drops come from its clause (`compile_rules_dropped`): the rules' analogue
  of `compile_ref_dropped`.
-/
import Proof.Compiler.Dropped
import Proof.Compiler.RuleRef
import Proof.Compiler.RuleChain

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} {S : EnfflashCore.Sem V}

theorem invR_chain_dropped {N0 : List String} (hinj : NamesInj M N0) {p0 q : EF.Program}
    (hrows0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → a0.name ∉ pnames q → ∀ i, RowsOut M σ i a0)
    (hrowsIn0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → a0.name ∉ pnames q → ∀ i, RowsIn M σ i a0) :
    ∀ {pk : EF.Program}, Compressed pk q → (pnames pk).Nodup → Inv M σ N0 p0 pk → InvR M σ N0 p0 pk →
      InvR M σ N0 p0 q
  | _, .refl _, _, _, h => h
  | _, .step a ha hs hm hq, hnd, h, hR => by
    obtain ⟨hsub, hna⟩ := step_drops ha hnd hm
    have hnd' := hsub.nodup hnd
    have hnq : a.name ∉ pnames q := fun hn => hna ((chain_names hq hnd').subset hn)
    exact invR_chain_dropped hinj hrows0 hrowsIn0 hq hnd'
      (inv_step hinj h ha hs hm (fun a0 h0 he => hrows0 a0 h0 (he ▸ hnq))
        (fun a0 h0 he => hrowsIn0 a0 h0 (he ▸ hnq)))
      (invR_step hinj h hR ha hs hm (fun a0 h0 he => hrows0 a0 h0 (he ▸ hnq))
        (fun a0 h0 he => hrowsIn0 a0 h0 (he ▸ hnq)))

theorem compress_rules_dropped {p q : EF.Program} (h : EF.compressAliasLets p = .ok q)
    (hnd : (pnames p).Nodup) {N0 : List String}
    (hN : ∀ it ∈ p.items, ∀ x ∈ itemNames it, x ∈ N0)
    (hNr : ∀ r ∈ p.rules, (∀ x ∈ ruleOut r, x ∈ N0) ∧ ∀ x ∈ hostVars r.trigger, x ∈ N0)
    (hinj : NamesInj M N0)
    (hrows0 : ∀ a0, EF.Item.let_ a0 ∈ p.items → a0.name ∉ pnames q → ∀ i, RowsOut M σ i a0)
    (hrowsIn0 : ∀ a0, EF.Item.let_ a0 ∈ p.items → a0.name ∉ pnames q → ∀ i, RowsIn M σ i a0) :
    List.Forall₂ (RuleRef M σ) p.rules q.rules := by
  have h0 : InvR M σ N0 p p := by
    unfold InvR
    have : ∀ l : List EF.RuleDef, (∀ r ∈ l, r ∈ p.rules) → List.Forall₂ (fun r r' => RuleRef M σ r r' ∧
        (∀ x ∈ ruleOut r', x ∈ N0) ∧ ∀ x ∈ hostVars r'.trigger, x ∈ N0) l l := by
      intro l hl
      induction l with
      | nil => exact .nil
      | cons r l ih => exact .cons ⟨ruleRef_refl r, hNr r (hl r (.head _))⟩ (ih fun x hx => hl x (.tail _ hx))
    exact this _ fun _ h => h
  exact (invR_chain_dropped hinj hrows0 hrowsIn0 (compress_chain h) hnd
    (fun it hit => ⟨⟨it, hit, itemRef_refl it⟩, hN it hit⟩) h0).imp fun {_ _} h => h.1

/-- **The rules of a compiled program** come from the rules `clauseRules` makes for the
    clauses, with obligations guarded, if the rows of each let that compression drops come
    from its clause. -/
theorem compile_rules_dropped {sg : Efc.Sig} {py : Option String} {tnf : Efc.Enf.TNFormula}
    {prog : EF.Program} (h : EF.compile sg py tnf = .ok prog) :
    ∃ mh en lets items, EF.compileLets sg tnf.letMap mh en lets 0 = .ok items ∧
      ∃ perClause, tnf.clauses.mapM EF.clauseRules = .ok perClause ∧ ∃ known,
      EF.compileStages sg tnf = .ok (items, perClause, known) ∧
      ∀ {M : EFNames V} {σ : Draft.Str S.voc} {N0 : List String},
      (∀ it ∈ items, ∀ x ∈ itemNames it, x ∈ N0) →
      (∀ r ∈ perClause.flatten.map (EF.guardObligation known),
        (∀ x ∈ ruleOut r, x ∈ N0) ∧ ∀ x ∈ hostVars r.trigger, x ∈ N0) → NamesInj M N0 →
      (∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ prog.items.map EF.Item.defName → ∀ i, RowsOut M σ i a0) →
      (∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ prog.items.map EF.Item.defName → ∀ i, RowsIn M σ i a0) →
      List.Forall₂ (RuleRef M σ) (perClause.flatten.map (EF.guardObligation known)) prog.rules := by
  simp only [EF.compile] at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨lets, hlets, h⟩ := bind_ok' h
  obtain ⟨items, hitems, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hnd
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨perClause, hpc, h⟩ := bind_ok' h
  obtain ⟨q, hq, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  -- the dependencies between the clauses
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Bool.not_eq_true] at hnd
  refine ⟨_, _, _, items, hitems, perClause, hpc,
    (items.filterMap EF.Item.table?).map (·.name) ++ (items.filterMap EF.Item.letDef?).map (·.name),
    by simp only [EF.compileStages, hlets, hitems, hpc, bind, Except.bind, pure, Except.pure],
    fun {M σ _} hN hNr hinj hrows hrowsIn => ?_⟩
  have aux : ∀ {p : EF.Program}, EF.compressAliasLets p = .ok q → p.items = items →
      (pnames p).Nodup ∧ "" ∉ pnames p := by
    intro p _ hi
    simp only [pnames, hi]
    exact ⟨by simpa using hnd.1, by simpa using hnd.2⟩
  obtain ⟨hnd', hne⟩ := aux hq rfl
  have hsub := chain_names (compress_chain hq) hnd'
  have hnq : pnames q = prog.items.map EF.Item.defName := by
    rw [← h]; exact (reorder_names fun h0 => hne (hsub.subset h0)).symm
  rw [← h]
  have e0 := compress_rules_dropped (M := M) (σ := σ) hq hnd' hN hNr hinj
    (fun a0 ha hn => hrows a0 ha (hnq ▸ hn)) (fun a0 ha hn => hrowsIn a0 ha (hnq ▸ hn))
  have e1 := reorder_rules (M := M) (σ := σ) q
  exact f2_comp (R := RuleRef M σ) (fun _ _ _ => RuleRef.trans) e0 e1

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V}
  {N : Names Efc.TVar V}

/-- **The rule of an effect of a clause, compiled and loaded.** -/
theorem clause_rule {sg : Efc.Sig} {py : Option String} {tnf : Efc.Enf.TNFormula} {prog : EF.Program}
    (h : EF.compile sg py tnf = .ok prog) {l : Core.Loaded} (hL : Load.load prog = .ok l) :
    ∃ s0 sf : Load.St, LoadProof.Ok s0 ∧ Step s0 sf ∧ LoadProof.Ok sf ∧ l.prog.excuses[0]? = some [] ∧
    (Load.loadGo prog).run {} = .ok (l, sf) ∧
    (∀ it ∈ prog.items, (∃ d ∈ l.prog.defs, DefOf s0 sf it d) ∨ FilterOf s0 sf it) ∧
    ∃ mh en lets items, EF.compileLets sg tnf.letMap mh en lets 0 = .ok items ∧
      ∃ perClause, tnf.clauses.mapM EF.clauseRules = .ok perClause ∧ ∃ known,
      EF.compileStages sg tnf = .ok (items, perClause, known) ∧
      ∀ {M : EFNames V} {σ : Draft.Str S.voc} {N0 : List String},
      (∀ it ∈ items, ∀ x ∈ itemNames it, x ∈ N0) →
      (∀ r ∈ perClause.flatten.map (EF.guardObligation known),
        (∀ x ∈ ruleOut r, x ∈ N0) ∧ ∀ x ∈ hostVars r.trigger, x ∈ N0) → NamesInj M N0 →
      (∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ prog.items.map EF.Item.defName → ∀ i, RowsOut M σ i a0) →
      (∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ prog.items.map EF.Item.defName → ∀ i, RowsIn M σ i a0) →
      ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ {ctx : Enf.Ctx} {m : Enf.LetMap} {lf : Logic.LEff S.voc},
        EffCorr N ctx m e lf →
        ∃ trig labelOf r rd, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
          RuleRef M σ (EF.guardObligation known r) rd ∧ rd ∈ prog.rules ∧
          ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
            (cr.when = .now → rd.validate = none) := by
  obtain ⟨s0, sf, hok0, hst, hoksf, h0, hrun, hits, hload⟩ := rule_loaded hL
  obtain ⟨mh, en, lets, items, hitems, perClause, hpc, known, hst', hR⟩ := compile_rules_dropped (S := S) h
  refine ⟨s0, sf, hok0, hst, hoksf, h0, hrun, hits, mh, en, lets, items, hitems, perClause, hpc, known, hst',
    fun {M σ _} hN hNr hinj hrows hrowsIn cl hcl e he ctx m lf hc => ?_⟩
  have hF := hR hN hNr hinj hrows hrowsIn
  obtain ⟨rs, hrs, -⟩ : ∃ rs, EF.clauseRules cl = .ok rs ∧ True := by
    obtain ⟨rs, hrs, hrel⟩ := rule_in_flatten.forall₂_mem_left'' (mapM_except_forall₂ hpc) cl hcl
    exact ⟨rs, hrel, trivial⟩
  obtain ⟨trig, labelOf, r, ht, hr, hrin⟩ := effect_rule (S := S) (N := N) hc he hrs
  have hmem := rule_in_flatten hpc hcl (r := r) (fun rs' h' => by rw [hrs] at h'; cases h'; exact hrin) known
  obtain ⟨i, rd, hi, hrd, href⟩ := rule_index hF hmem
  obtain ⟨sec, hsec, cr, hcr, hof, hnow⟩ := hload i rd hi hrd
  exact ⟨trig, labelOf, r, rd, ht, hr, href, List.mem_of_getElem? hrd, sec, hsec, cr, hcr, hof, hnow⟩

end EnfflashVerified
