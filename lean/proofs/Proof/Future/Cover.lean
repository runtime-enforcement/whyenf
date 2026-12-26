/-
  `covered_one` for any structure `S'` of the logic, not only `withObl σA Γ`: the trigger read
  on `S'` implies the compiler's on `σA`, and the rule's events, the clause's effect and its
  excuse carry over from `withObl σA Γ` to `S'` (for the lets that read the future, whose rows
  on `S'` are their bodies' models: `Proof/Future`).
-/
import Proof.Compiler.CoverMain
import Proof.Future.Rel

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace
open EnfflashCore.Ext

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}


namespace Future

/-- The main triggers carry over from the logic's structure to the engine's (they read the lets
    that read the future positively, and not their obligations). -/
def OccMain (N : Names Efc.TVar V) (σA : Str S.voc.toSignature) (Γ : Set (Obl S.voc)) (Fs : List (FLet S.voc))
    (tnf : Enf.TNFormula) : Prop :=
  ∀ cl ∈ tnf.clauses.take tnf.mainCount, ∀ τ, formula N (EF.triggerFormula cl.trigger) = some τ →
    ∀ w i, τ.sat (withObl (withFut σA (withObl σA Γ) Fs) Γ) w i → τ.sat (withObl σA Γ) w i

/-- The let clauses' triggers, without the request, carry over from the logic's structure to the
    engine's. -/
def OccLet (N : Names Efc.TVar V) (σA : Str S.voc.toSignature) (Γ : Set (Obl S.voc)) (Fs : List (FLet S.voc))
    (tnf : Enf.TNFormula) : Prop :=
  ∀ cl ∈ tnf.clauses.drop tnf.mainCount, ∀ g t0, cl.trigger = addG g t0 → ∀ τ,
    formula N (EF.triggerFormula t0) = some τ → ∀ w i, τ.sat (withObl (withFut σA (withObl σA Γ) Fs) Γ) w i → τ.sat (withObl σA Γ) w i

/-- The held excuses of the clauses' effects in the context `ctx` carry over from the engine's
    structure to the logic's. -/
def EffAll (N : Names Efc.TVar V) (σA : Str S.voc.toSignature) (Γ : Set (Obl S.voc)) (Fs : List (FLet S.voc))
    (tnf : Enf.TNFormula) (ctx : Enf.Ctx) : Prop :=
  ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, (EF.Effect.held e).isSome → ∀ m (lf : LEff S.voc), EffCorr N ctx m e lf →
    ∀ v j, lf.xi.sat (withObl σA Γ) v j → lf.xi.sat (withObl (withFut σA (withObl σA Γ) Fs) Γ) v j


/-- The held excuses of the effects in the context `ctx` and the let map `m` hold on
    `withObl σA Γ` wherever the engine applies them (the `hexd` of `covered_one_gen`). -/
abbrev HexdOn (M : EFNames V) (N : Names Efc.TVar V) {l : Efc.Core.Loaded} {prog : engine.Program V}
    {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
    {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    (σA : Str S.voc.toSignature) (Γ : Set (Obl S.voc)) (s0 sf : Load.St) (known : List String)
    (pg : EF.Program) (tnf : Enf.TNFormula) (ctx : Enf.Ctx) (m : Enf.LetMap) : Prop :=
  ∀ {e : Enf.Effect} {hh : Enf.Held} {lf : LEff S.voc} {rd : EF.RuleDef} {cr : Core.Rule},
    EF.Effect.held e = some hh → EffCorr N ctx m e lf → RuleOf s0 sf l.prog.excuses rd cr →
    EffRule M σA known pg tnf e rd →
    ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
    (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
    ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
    (∀ n ∈ Efc.Load.firstNums cr.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
    ∀ N', (whenBack er.when).1 = some N' → ∀ j n v, v.Covers Vs →
      (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v j →
      j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N') →
      (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
        (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N')) v →
        lf.xi.sat (withObl σA Γ) v j

/-- In every context whose held lets are `Hd` (those of the formula, which the lets' clauses are
    replayed with), the held excuses hold (`HexdOn`) and carry over (`EffAll`). -/
abbrev HeldAll (M : EFNames V) (N : Names Efc.TVar V) {l : Efc.Core.Loaded} {prog : engine.Program V}
    {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
    {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    (σA : Str S.voc.toSignature) (Γ : Set (Obl S.voc)) (Fs : List (FLet S.voc)) (s0 sf : Load.St)
    (known : List String) (pg : EF.Program) (tnf : Enf.TNFormula) (Hd : List Enf.LetD) : Prop :=
  ∀ ctx m, ctx.held = Hd → HexdOn S M N hρ hall σA Γ s0 sf known pg tnf ctx m ∧ EffAll S N σA Γ Fs tnf ctx

end Future

/-- **The rule of an effect acts on the effect's event**, with the effect's sign. -/
theorem effect_rule_target {M : EFNames V} {N : Names Efc.TVar V} (hC : Compat M N) {e : Enf.Effect}
    {labelOf : String → Option String} {trig : EF.EClause} {r : EF.RuleDef}
    (hre : EF.effectRule labelOf trig e = some r) {known : List String} {rd : EF.RuleDef}
    {σ : Str S.voc.toSignature} (href : RuleRef M σ (EF.guardObligation known r) rd)
    {s0 sf : Load.St} {exs : List (List Core.Clause)} {cr : Core.Rule} (hof : RuleOf s0 sf exs rd cr)
    (hA : Agree M sf) {er : engine.Rule V} (hl : liftRule cr = some er) :
    ∃ n c, EF.effTarget e = some (n, c) ∧ er.event = N.ev n ∧ signOf er.cause = signOf c := by
  have h1 := congrArg EF.RuleDef.event href.1
  have h2 := congrArg EF.RuleDef.event (guardObligation_shape known r)
  have h3 := congrArg EF.RuleDef.action href.1
  have h4 := congrArg EF.RuleDef.action (guardObligation_shape known r)
  simp only at h1 h2 h3 h4
  have hev : rd.event = r.event := h1.trans h2
  have hac : rd.action = r.action := h3.trans h4
  have hc : er.cause = cr.cause := by
    simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hl
    rfl
  rw [rule_event hof hA hl, hc, hof.2.2.1, hev, hac]
  cases e <;> simp only [EF.effectRule, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, Option.bind_none, reduceCtorEq] at hre <;> subst hre <;>
    exact ⟨_, _, rfl, hC.rel _, rfl⟩

namespace Future

/-- The effects' events carry over from the engine's structure to the logic's, with their signs. -/
def SigE (N : Names Efc.TVar V) (σA : Str S.voc.toSignature) (Γ : Set (Obl S.voc)) (Fs : List (FLet S.voc))
    (tnf : Enf.TNFormula) : Prop :=
  ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ n c, EF.effTarget e = some (n, c) → ∀ ts w k,
    Signed (signOf c) (N.ev n) ts (withObl σA Γ) w k →
      Signed (signOf c) (N.ev n) ts (withObl (withFut σA (withObl σA Γ) Fs) Γ) w k

end Future

/-- An immediate causation carries over with its event. -/
theorem eff_now_transfer {N : Names Efc.TVar V} {ctx : Enf.Ctx} {m : Enf.LetMap} {e : Enf.Effect}
    {lf : LEff S.voc} (hec : EffCorr N ctx m e lf) {labelOf : String → Option String} {trig : EF.EClause}
    {r : EF.RuleDef} (hre : EF.effectRule labelOf trig e = some r) (ha : (r.action == .cause) = true)
    (hd : (r.delay.isSome || r.tpOffset.isSome) = false) {S1 S2 : Str S.voc.toSignature} {dl : ℕ → ℕ}
    (hsig : ∀ n c, EF.effTarget e = some (n, c) → ∀ ts w k,
      Signed (signOf c) (N.ev n) ts S1 w k → Signed (signOf c) (N.ev n) ts S2 w k)
    (w : Val S.voc) (i : ℕ) (h : lf.Holds S1 dl w i) : lf.Holds S2 dl w i := by
  obtain ⟨n, ts, rfl, -, -⟩ := immediate_cau hre hec ha hd
  simp only [EffCorr] at hec; subst hec
  exact hsig n true rfl _ w i h

/-- **`covered_one` on any structure `S'`** to which the trigger, the rules' events, the effect
    and its excuse carry over. -/
theorem covered_one_gen (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {S' : Str S.voc.toSignature}
    {ctx : Enf.Ctx} {m : Enf.LetMap} {tnf : Enf.TNFormula} {pg : EF.Program} {known : List String}
    (hobk : EF.oblEffectsOk tnf = true)
    (hsfr : EF.startFree tnf = true) (hha : EF.heldArgsOk tnf = true) (hsup : EF.supEffectsOk tnf = true)
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hΓl : ∀ x ∈ tnf.letNames, (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ)
    (har : ∀ x ∈ tnf.letNames, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hA : Agree M sf)
    (hR : Reord M sf.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (h0 : l.prog.excuses[0]? = some [])
    (hrule : ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ {lf : LEff S.voc}, EffCorr N ctx m e lf →
      ∃ trig labelOf r rd, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
        RuleRef M σA (EF.guardObligation known r) rd ∧ rd ∈ pg.rules ∧
        ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
          (cr.when = .now → rd.validate = none))
    (hS : ∀ r ∈ pg.rules, ∀ i, SameAt M σA σP i (EF.clauseNames r.trigger))
    {tpw : ℕ → V} (htpIn : TpUsed tnf → ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpw i])
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hev : ∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
      ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = M.rel n →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    {c : LClause S.voc} {cl : Enf.Clause} (hcl' : cl ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ cl.effects)
    (hec : EffCorr N ctx m e c.eff) {τ : UFormula S.voc} (hτ : formula N (EF.triggerFormula cl.trigger) = some τ)
    (Θ : ℕ → Paper.Val S.voc → Prop)
    (htσ : ∀ w i, w.Covers c.vars → Θ i w → c.trig.sat S' w i → τ.sat σA w i)
    (hexd : ∀ {hh : Enf.Held} {lf : LEff S.voc} {rd : EF.RuleDef} {cr : Core.Rule},
      EF.Effect.held e = some hh → EffCorr N ctx m e lf → RuleOf s0 sf l.prog.excuses rd cr →
      EffRule M σA known pg tnf e rd →
      ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
      ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
      (∀ n ∈ Efc.Load.firstNums cr.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
      ∀ N, (whenBack er.when).1 = some N → ∀ j n v, v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v j →
        j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N) →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N)) v →
          lf.xi.sat (withObl σA Γ) v j)
    (hsigT : ∀ n c, EF.effTarget e = some (n, c) → ∀ ts w k,
      Signed (signOf c) (N.ev n) ts (withObl σA Γ) w k → Signed (signOf c) (N.ev n) ts S' w k)
    (hxiT : (EF.Effect.held e).isSome → ∀ v j, c.eff.xi.sat (withObl σA Γ) v j → c.eff.xi.sat S' v j) :
    ∃ (ℓ : Option Paper.Label) (α : Paper.Sign) (p : S.voc.ℰ) (ts : List (Paper.Term S.voc))
      (dl nx : Option ℕ) (cl' : Paper.Clause S.voc) (V' : Set S.voc.𝕍) (ξ : UFormula S.voc),
      Paper.Item.rule ℓ α p ts dl nx cl' ∈ (readback S l prog kinds ws tpv).prog.items ∧
      (∃ sec ∈ (readback S l prog kinds ws tpv).prog.sections, Paper.Item.rule ℓ α p ts dl nx cl' ∈ sec.2) ∧
      p ∈ plainEvents (readback S l prog kinds ws tpv) ∧
      RuleOk (readback S l prog kinds ws tpv) Cau Sup hρ hall (.rule ℓ α p ts dl nx cl') α p ts dl nx cl' V' ξ
        S' ∧
      (∀ m w, Signed α p ts (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) w m →
        Signed α p ts S' w m) ∧
      ∀ w i, w.Covers c.vars → Θ i w →
        c.trig.sat S' w i →
        c.eff.Holds S' (dlI _ Cau Sup hρ hall) w i ∨ ∃ w' : Paper.Val S.voc,
          ((ruleClause α p ts dl nx cl' ξ).eff.Holds S' (dlI _ Cau Sup hρ hall) w' i →
            c.eff.Holds S' (dlI _ Cau Sup hρ hall) w i) ∧
          w'.Covers V' ∧ (Mean.clauseF cl').sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) w' i := by
  obtain ⟨trig, labelOf, r, rd, ht, hre, href, hrd, sec, hsec, cr, hcr, hof, hnow⟩ :=
    hrule cl hcl' e he hec
  have hobl := hobl_main hC hobk hcl' he hec hre (σ := σA) hΓl har known (dlI _ Cau Sup hρ hall)
  have hsig : ∀ {er : engine.Rule V}, liftRule cr = some er → ∀ n w,
      Signed (signOf er.cause) er.event (Terms.abs S er.args) (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) w n →
      Signed (signOf er.cause) er.event (Terms.abs S er.args) S' w n :=
    fun hl n w hs => by
      obtain ⟨x, c0, htg, hev', hsg⟩ := effect_rule_target S hC hre href hof hA hl
      have := rule_signed hof hA
        (hev rd.event (by rw [hof.2.1.1]; rfl) hof.2.1.2)
        (sup_nob S hC hsup hcl' he hre href hΓ hinj hinj') hl _ n w hs
      rw [hsg, hev'] at this ⊢
      exact hsigT x c0 htg _ w n this
  have hstart := fun i (hb : (EF.Effect.held e).any (·.marker) = true) =>
    hstart_of (htpIn ⟨cl, hcl', e, he, hb⟩) _ i hb
  cases hh : EF.Effect.held e with
  | none =>
    exact covered_clause S table hok hr hF hp hk hAr hC hid hσ hec hτ _ htσ ht hre known href hok0 hoksf
      hA hR hsec hcr hof (hS rd hrd) (fun i hm => hstart i hm) hsv (startFree_trig hsfr hcl')
      (startFree_params hsfr hcl' he hre) (fun w i h1 h2 h3 h4 => eff_now_transfer S hec hre (Bool.and_eq_true_iff.1 h1).1 h2 hsigT w i
        (hobl w i h1 h2 h3 h4)) hsig (.neg .top)
      (fun _ _ _ _ h => absurd h (by simp [UFormula.sat]))
      (xi_none S hp h0 hof (validate_none S href hre hh) _)
  | some hh' =>
    exact covered_clause S table hok hr hF hp hk hAr hC hid hσ hec hτ _ htσ ht hre known href hok0 hoksf
      hA hR hsec hcr hof (hS rd hrd) (fun i hm => hstart i hm) hsv (startFree_trig hsfr hcl')
      (startFree_params hsfr hcl' he hre) (fun w i h1 h2 h3 h4 => eff_now_transfer S hec hre (Bool.and_eq_true_iff.1 h1).1 h2 hsigT w i
        (hobl w i h1 h2 h3 h4)) hsig c.eff.xi
      (held_xi_keep hN hid hC hh hec hre href hof hA hoksf
        (fun x hx => (heldArgs_mem hha hcl' he hh x hx).2) _)
      (xi_held S hN hid hC hh hec (fun x hx => (heldArgs_mem hha hcl' he hh x hx).1) hre href hof hnow hA _
        (fun k hl hx Vs hb hn N hw j n v hv hs hj ht' ha => hxiT (by rw [hh]; rfl) v j
          (hexd hh hec hof ⟨cl, hcl', he, trig, labelOf, r, ht, hre, href, hrd⟩ k hl hx Vs hb hn N hw j n v hv hs hj ht' ha)))

/-- **`Covered` for the main clauses, on the logic's structure with the lets that read the
    future** (`Future.withFut`): the main triggers read these lets positively. -/
theorem covered_main_fut (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} {Fs : List (Future.FLet S.voc)}
    (hP : P (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ))
    (hRel : RelP (Future.futPol Γ Fs) (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) (withObl σA Γ))
    {ctx : Enf.Ctx} {m : Enf.LetMap} {tnf : Enf.TNFormula} {pg : EF.Program} {known : List String}
    (hchk : EF.triggersReservedOk tnf = true) (hobk : EF.oblEffectsOk tnf = true)
    (hsfr : EF.startFree tnf = true) (hha : EF.heldArgsOk tnf = true) (hsup : EF.supEffectsOk tnf = true)
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hΓl : ∀ x ∈ tnf.letNames, (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ)
    (har : ∀ x ∈ tnf.letNames, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hA : Agree M sf)
    (hR : Reord M sf.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (h0 : l.prog.excuses[0]? = some [])
    (hrule : ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ {lf : LEff S.voc}, EffCorr N ctx m e lf →
      ∃ trig labelOf r rd, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
        RuleRef M σA (EF.guardObligation known r) rd ∧ rd ∈ pg.rules ∧
        ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
          (cr.when = .now → rd.validate = none))
    (hS : ∀ r ∈ pg.rules, ∀ i, SameAt M σA σP i (EF.clauseNames r.trigger))
    {tpw : ℕ → V} (htpIn : TpUsed tnf → ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpw i])
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hev : ∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
      ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = M.rel n →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hexd : ∀ {e : Enf.Effect} {hh : Enf.Held} {lf : LEff S.voc} {rd : EF.RuleDef} {cr : Core.Rule},
      EF.Effect.held e = some hh → EffCorr N ctx m e lf → RuleOf s0 sf l.prog.excuses rd cr →
      EffRule M σA known pg tnf e rd →
      ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
      ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
      (∀ n ∈ Efc.Load.firstNums cr.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
      ∀ N, (whenBack er.when).1 = some N → ∀ j n v, v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v j →
        j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N) →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N)) v →
          lf.xi.sat (withObl σA Γ) v j)
    {C : Set (LClause S.voc)} (hcov : Covers P N ctx m C (tnf.clauses.take tnf.mainCount))
    (hocc : Future.OccMain S N σA Γ Fs tnf)
    (hsigT : Future.SigE S N σA Γ Fs tnf)
    (heffT : Future.EffAll S N σA Γ Fs tnf ctx) :
    Covered S (readback S l prog kinds ws tpv) Cau Sup hρ hall (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) C := by
  intro c hc
  obtain ⟨cl, hcl, e, he, hcorr⟩ := hcov c hc
  have hcl' : cl ∈ tnf.clauses := List.mem_of_mem_take hcl
  obtain ⟨-, hec, -, τ, hτ, -, hmon⟩ := hcorr
  obtain ⟨ℓ, α, p, ts, dl, nx, cl', V', ξ, h1, h2, h3, h4, h5, h6⟩ :=
    covered_one_gen S table hok hr hF hp hk hAr hN hC hid hσ hobk hsfr hha hsup hΓ hΓl har hinj hinj' hok0 hoksf hA
      hR h0 hrule hS htpIn hsv hev hcl' he hec hτ (fun _ _ => True)
      (fun w i _ _ h => (main_trigger_withObl hC hτ (triggersReserved_mem hchk hcl) hΓ hinj hinj' w i).1
        (hocc cl hcl τ hτ w i (hmon _ hP w i h))) hexd (hsigT cl hcl' e he)
      (fun hs => heffT cl hcl' e he hs _ _ hec)
  exact ⟨ℓ, α, p, ts, dl, nx, cl', V', ξ, h1, h2, h3, h4, h5, fun w i hw ht => h6 w i hw trivial ht⟩

/-- **`covered_let` on the logic's structure with the lets that read the future.** -/
theorem covered_let_fut (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} {Fs : List (Future.FLet S.voc)}
    (hP : P (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ))
    (hRel : RelP (Future.futPol Γ Fs) (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) (withObl σA Γ))
    {ctx : Enf.Ctx} {m : Enf.LetMap} {tnf : Enf.TNFormula} {pg : EF.Program} {known : List String}
    (hlr : EF.letTriggersReservedOk tnf = true) (hobk : EF.oblEffectsOk tnf = true)
    (hsfr : EF.startFree tnf = true) (hha : EF.heldArgsOk tnf = true) (hsup : EF.supEffectsOk tnf = true)
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hΓl : ∀ x ∈ tnf.letNames, (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ)
    (har : ∀ x ∈ tnf.letNames, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hA : Agree M sf)
    (hR : Reord M sf.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (h0 : l.prog.excuses[0]? = some [])
    (hrule : ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ {lf : LEff S.voc}, EffCorr N ctx m e lf →
      ∃ trig labelOf r rd, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
        RuleRef M σA (EF.guardObligation known r) rd ∧ rd ∈ pg.rules ∧
        ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
          (cr.when = .now → rd.validate = none))
    (hS : ∀ r ∈ pg.rules, ∀ i, SameAt M σA σP i (EF.clauseNames r.trigger))
    {tpw : ℕ → V} (htpIn : TpUsed tnf → ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpw i])
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hev : ∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
      ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = M.rel n →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    {Hd : List Enf.LetD} (hlhf : Future.HeldAll S M N hρ hall σA Γ Fs s0 sf known pg tnf Hd) (hctxH : ctx.held = Hd)
    {n : String} {args : List (Efc.TVar × Option Efc.Ty)} {cs0 : List Enf.Clause}
    (hshape : ∀ cl0 ∈ cs0, { cl0 with
      trigger := (addG (Enf.mkF (.pred n (args.map fun a => Enf.dummyVar a.1))) cl0.trigger) } ∈
        tnf.clauses.drop tnf.mainCount)
    {C : Set (LClause S.voc)} (hcov : Covers P N ctx m C cs0)
    (hocc : ∀ cl0 ∈ cs0, ∀ τ, formula N (EF.triggerFormula cl0.trigger) = some τ →
      ∀ w i, τ.sat (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) w i → τ.sat (withObl σA Γ) w i)
    (hsigT : Future.SigE S N σA Γ Fs tnf) :
    CoveredUnder S (readback S l prog kinds ws tpv) Cau Sup hρ hall (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) C
      (fun i w => Asked σA (N.ev n) (args.map fun a => N.var a.1) i w) := by
  intro c hc
  obtain ⟨cl0, hcl0, e, he, hcorr⟩ := hcov c hc
  have hmem := hshape cl0 hcl0
  obtain ⟨-, hec, -, τ0, hτ0, -, hmon⟩ := hcorr
  obtain ⟨τ, hτ, himp⟩ := guarded_trigger (request_formula (S := S) (N := N) n args) hτ0
  exact covered_one_gen S table hok hr hF hp hk hAr hN hC hid hσ hobk hsfr hha hsup hΓ hΓl har hinj hinj' hok0 hoksf hA
    hR h0 hrule hS htpIn hsv hev (List.mem_of_mem_drop hmem) he hec hτ _
    (fun w i _ hΘ h => himp σA w i (asked_pred hΘ)
      ((main_trigger_withObl hC hτ0 (let_body_reserved hlr hmem rfl) hΓ hinj hinj' w i).1
        (hocc cl0 hcl0 τ0 hτ0 w i (hmon _ hP w i h))))
    (fun hh hc hro hER => (hlhf ctx m hctxH).1 hh hc hro hER) (hsigT _ (List.mem_of_mem_drop hmem) e he)
    (fun hs => (hlhf ctx m hctxH).2 _ (List.mem_of_mem_drop hmem) e he hs _ _ hec)

/-- **`let_obl` on the logic's structure with the lets that read the future.** -/
theorem let_obl_fut (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hAg : AggArity S l) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} {Fs : List (Future.FLet S.voc)}
    (hP : P (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ))
    (hRel : RelP (Future.futPol Γ Fs) (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) (withObl σA Γ))
    (hobF : ∀ f ∈ Fs, ∀ o ∈ Γ, f.e ≠ o.2.1)
    {ctx : Enf.Ctx} {m : Enf.LetMap} {tnf : Enf.TNFormula} {pg : EF.Program} {known : List String}
    (hlr : EF.letTriggersReservedOk tnf = true) (hobk : EF.oblEffectsOk tnf = true)
    (hsfr : EF.startFree tnf = true) (hha : EF.heldArgsOk tnf = true) (hsup : EF.supEffectsOk tnf = true)
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hΓl : ∀ x ∈ tnf.letNames, (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ)
    (har : ∀ x ∈ tnf.letNames, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hA : Agree M sf)
    (hR : Reord M sf.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (h0 : l.prog.excuses[0]? = some [])
    (hrule : ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ {lf : LEff S.voc}, EffCorr N ctx m e lf →
      ∃ trig labelOf r rd, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
        RuleRef M σA (EF.guardObligation known r) rd ∧ rd ∈ pg.rules ∧
        ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
          (cr.when = .now → rd.validate = none))
    (hS : ∀ r ∈ pg.rules, ∀ i, SameAt M σA σP i (EF.clauseNames r.trigger))
    {tpw : ℕ → V} (htpIn : TpUsed tnf → ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpw i])
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hev : ∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
      ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = M.rel n →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    {Hd : List Enf.LetD} (hlhf : Future.HeldAll S M N hρ hall σA Γ Fs s0 sf known pg tnf Hd) (hctxH : ctx.held = Hd)
    (hτ : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o')
    {ob : Obl S.voc} (hob : ob ∈ Γ) {n : String} (hn : ob.2.1 = N.ev n)
    {args : List (Efc.TVar × Option Efc.Ty)} (hnd : (args.map fun a => N.var a.1).Nodup)
    (hlen : S.voc.ι ob.2.1 = (args.map fun a => N.var a.1).length)
    {body : UFormula S.voc} (hfv : body.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hcl : Clean body {x | x ∈ args.map fun a => N.var a.1})
    (hmean : LetMeansFor (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) ob.2.2 ob.1 (args.map fun a => N.var a.1) body)
    {Γ₀ : Set (Obl S.voc)} {𝒞 : Logic.CSet S.voc} (hrw : Rw Γ₀ P (Mode.ofSign ob.2.2) body 𝒞)
    {C : Set (LClause S.voc)} (hC𝒞 : C ∈ 𝒞) {cs0 : List Enf.Clause}
    (hshape : ∀ cl0 ∈ cs0, { cl0 with
      trigger := (addG (Enf.mkF (.pred n (args.map fun a => Enf.dummyVar a.1))) cl0.trigger) } ∈
        tnf.clauses.drop tnf.mainCount)
    (hcov : Covers P N ctx m C cs0)
    (hocc : ∀ cl0 ∈ cs0, ∀ τ, formula N (EF.triggerFormula cl0.trigger) = some τ →
      ∀ w i, τ.sat (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) w i → τ.sat (withObl σA Γ) w i)
    (hsigT : Future.SigE S N σA Γ Fs tnf) :
    LetObl (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) σA (dlI _ Cau Sup hρ hall) Γ₀ P ob := by
  have hcu := covered_let_fut S table hok hr hF hp hk hAr hN hC hid hσ hP hRel hlr hobk hsfr hha hsup hΓ hΓl har
    hinj hinj' hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hlhf hctxH hshape hcov hocc hsigT
  have hsat := satrel_under S table hok hAg hp hk hr hρ hall hAr (S' := (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ)) hτ hcu
  refine ⟨Future.askedIn_fut hobF hob (withObl_askedIn hob hdis hfun), .inr ⟨_, body, 𝒞, C, hnd, hlen, hfv, hcl, hmean, hrw, hC𝒞,
    fun i c hc w hw hΘ ht => hsat i c hc w hw (by rw [← hn]; exact hΘ.1) ht⟩⟩

end EnfflashVerified
