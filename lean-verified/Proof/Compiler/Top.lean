/-
  The derivation that `readback_sound` asks of each run (`run_derivation`): the structure
  `withObl σA Γ`, the alternative that `replay_sound` gives for the formula's clauses, which
  `covered_main` covers, and the lets' obligations, enforced by their clauses (`LetObl`, which
  `let_obl` gives for each).
-/
import Proof.Compiler.CoverMain
import Proof.Compiler.Checked
import Proof.Compiler.Replay2
import Proof.Compiler.LetRecipe

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace
open EnfflashCore.Ext

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **What `readback_sound` asks of a run.** -/
theorem run_derivation (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} (hP : P (withObl σA Γ))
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
    (htpIn : ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpv i])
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
    {f : Enf.TF} {d : Enf.Deriv} {φ : UFormula S.voc}
    (hrep : Enf.replay ctx m .cau f d = some (tnf.clauses.take tnf.mainCount))
    (hpl : f.plain = true) (hφ : formula N f = some φ) (hinjV : Set.InjOn N.var (Vs f))
    (H : Hyp P Γ N m) (hτ : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    {E0 : Set S.voc.ℰ} (hφE : φ.names ⊆ E0)
    (hE : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e ∈ E0 →
      (ev ∈ σA.D i ↔ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i))
    (hEo : ∀ e ∈ E0, ∀ o ∈ Γ, e ≠ o.2.1)
    (hlets : ∃ obs : List (Obl S.voc), Γ = {o | o ∈ obs} ∧ ∀ k (hk : k < obs.length),
      LetObl (withObl σA Γ) σA (dlI _ Cau Sup hρ hall) {o | o ∈ obs.take k} P obs[k]) :
    ∃ (S' : Paper.Str S.voc.toSignature) (E : Set S.voc.ℰ) (Γ' : Set (Obl S.voc))
      (P' : Paper.Str S.voc.toSignature → Prop) (𝒞 : Logic.CSet S.voc) (C : Set (LClause S.voc)),
      AgreesOS S _ Cau Sup hρ hall S' E ∧ E0 ⊆ E ∧ OblSem S' Γ' ∧ P' S' ∧ Rw Γ' P' .C φ 𝒞 ∧ C ∈ 𝒞 ∧
      Covered S (readback S l prog kinds ws tpv) Cau Sup hρ hall S' C ∧ S' = withObl σA Γ := by
  obtain ⟨-, 𝒞, hrw, C, hC𝒞, hcov⟩ := replay_sound H ctx d .cau f _ φ hrep hpl hφ hinjV
  rw [modeOf_C rfl] at hrw
  obtain ⟨obs, hobs, hko⟩ := hlets
  have hos : OblSem (withObl σA Γ) Γ := by
    have := oblsem_list hP obs hko
    rwa [← hobs] at this
  refine ⟨withObl σA Γ, E0, Γ, P, 𝒞, C, ⟨by rw [withObl_τ, hτ], fun i ev he =>
    (withObl_agree (hEo ev.e he)).trans (hE i ev he)⟩, subset_rfl, hos, hP, hrw, hC𝒞, ?_, rfl⟩
  exact covered_main S table hok hr hF hp hk hAr hN hC hid hσ hP hchk hobk hsfr hha hsup hΓ hΓl har hinj hinj'
    hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hexd hcov

/-- **A let's obligation, from the recipe of its clauses** (one part, no filter conjunct), when
    enforcing the part's body `φ` enforces the let's `body` (`hlift`: the same formula, or
    `once I φ` with `0 ∈ I` by `once_lift`). -/
theorem let_obl_recipe (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hAg : AggArity S l) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} (hP : P (withObl σA Γ))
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
    (htpIn : ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpv i])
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
    (hτ : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o')
    {sg : Efc.Sig} {r : Enf.LetRecipe} {d : Enf.Deriv} {cs : List Enf.Clause}
    {p : Enf.LetPart} (hpp : r.parts = [p]) (hx : r.extra = none) (hreb : Enf.rebuildLet sg r d = some cs)
    (hcs : ∀ cl ∈ cs, cl ∈ tnf.clauses.drop tnf.mainCount)
    (hctx : ctx = { sg, b := p.b, allowTable := p.allowTable, held := p.held }) (hm : m = p.m)
    {Γ₀ : Set (Obl S.voc)} (H : Hyp P Γ₀ N p.m) (hpl : p.body.plain = true) {φ body : UFormula S.voc}
    (hφ : formula N p.body = some φ) (hinjV : Set.InjOn N.var (Vs p.body))
    {ob : Obl S.voc} (hob : ob ∈ Γ)
    (hn : ob.2.1 = N.ev (if Enftype.isCausable p.t then s!"Cau_{r.name}" else s!"Sup_{r.name}"))
    (hlift : ∀ 𝒞, Rw Γ₀ P (modeOf p.t) φ 𝒞 → Rw Γ₀ P (Mode.ofSign ob.2.2) body 𝒞)
    (hnd : (r.args.map fun a => N.var a.1).Nodup)
    (hlen : S.voc.ι ob.2.1 = (r.args.map fun a => N.var a.1).length)
    (hfv : body.fv ⊆ {x | x ∈ r.args.map fun a => N.var a.1})
    (hcl : Clean body {x | x ∈ r.args.map fun a => N.var a.1})
    (hmean : LetMeansFor (withObl σA Γ) ob.2.2 ob.1 (r.args.map fun a => N.var a.1) body) :
    LetObl (withObl σA Γ) σA (dlI _ Cau Sup hρ hall) Γ₀ P ob := by
  subst hctx hm
  obtain ⟨-, 𝒞, hrw, C, hC𝒞, cs1, hcov, hsh⟩ := recipe_covers hpp hx hreb H hpl hφ hinjV
  replace hrw := hlift _ hrw
  exact let_obl S table hok hr hAg hF hp hk hAr hN hC hid hσ hP hlr hobk hsfr hha hsup hΓ hΓl har hinj hinj'
    hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hexd hτ hdis hfun hob hn hnd hlen hfv hcl hmean hrw hC𝒞
    (fun cl0 h0 => hcs _ (hsh cl0 h0)) hcov

/-- **`covered_let` for clauses with a filter conjunct `x`**, under a condition `Ψ` where `x` holds. -/
theorem covered_let_x (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} (hP : P (withObl σA Γ))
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
    (htpIn : ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpv i])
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
    {n : String} {args : List (Efc.TVar × Option Efc.Ty)} {cs0 : List Enf.Clause}
    {x : Enf.TF} (hxp : x.plain = true) {χ : UFormula S.voc} (hx : formula N x = some χ)
    (hshape : ∀ cl0 ∈ cs0, addX x { cl0 with
      trigger := (addG (Enf.mkF (.pred n (args.map fun a => Enf.dummyVar a.1))) cl0.trigger) } ∈
        tnf.clauses.drop tnf.mainCount)
    (Ψ : ℕ → Paper.Val S.voc → Prop) (hΨ : ∀ i w, Ψ i w → χ.sat (withObl σA Γ) w i)
    {C : Set (LClause S.voc)} (hcov : Covers P N ctx m C cs0) :
    CoveredUnder S (readback S l prog kinds ws tpv) Cau Sup hρ hall (withObl σA Γ) C
      (fun i w => Asked σA (N.ev n) (args.map fun a => N.var a.1) i w ∧ Ψ i w) := by
  intro c hc
  obtain ⟨cl0, hcl0, e, he, hcorr⟩ := hcov c hc
  have hmem := hshape cl0 hcl0
  obtain ⟨hp0, hec, -, τ0, hτ0, -, hmon⟩ := hcorr
  obtain ⟨τ1, hτ1, himp1⟩ := extra_trigger hN hτ0 hp0 hxp hx
  obtain ⟨τ, hτ, himp⟩ := guarded_trigger (request_formula (S := S) (N := N) n args) hτ1
  exact covered_one S table hok hr hF hp hk hAr hN hC hid hσ hobk hsfr hha hsup hΓ hΓl har hinj hinj' hok0 hoksf hA
    hR h0 hrule hS htpIn hsv hev hexd (List.mem_of_mem_drop hmem) he hec hτ _
    (fun w i _ hΘ h => himp σA w i (asked_pred hΘ.1)
      ((main_trigger_withObl hC hτ1 (let_body_reserved hlr hmem rfl) hΓ hinj hinj' w i).1
        (himp1 _ w i (hmon _ hP w i h) (hΨ i w hΘ.2))))


/-- **A let's obligation from its clauses covered under its pending request.** -/
theorem let_obl_of_cu (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hAg : AggArity S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {σA : Paper.Str S.voc.toSignature} {Γ : Set (Obl S.voc)}
    (hτ : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o')
    {ob : Obl S.voc} (hob : ob ∈ Γ) {xs : List S.voc.𝕍} (hnd : xs.Nodup) (hlen : S.voc.ι ob.2.1 = xs.length)
    {body : UFormula S.voc} (hfv : body.fv ⊆ {x | x ∈ xs}) (hcl : Clean body {x | x ∈ xs})
    (hmean : LetMeansFor (withObl σA Γ) ob.2.2 ob.1 xs body)
    {Γ₀ : Set (Obl S.voc)} {P : Paper.Str S.voc.toSignature → Prop} {𝒞 : Logic.CSet S.voc}
    (hrw : Rw Γ₀ P (Mode.ofSign ob.2.2) body 𝒞) {C : Set (LClause S.voc)} (hC𝒞 : C ∈ 𝒞)
    (hcu : CoveredUnder S (readback S l prog kinds ws tpv) Cau Sup hρ hall (withObl σA Γ) C
      (fun i w => Asked σA ob.2.1 xs i w ∧ Logic.Pending (withObl σA Γ) ob xs i w)) :
    LetObl (withObl σA Γ) σA (dlI _ Cau Sup hρ hall) Γ₀ P ob :=
  ⟨withObl_askedIn hob hdis hfun, .inr ⟨xs, body, 𝒞, C, hnd, hlen, hfv, hcl, hmean, hrw, hC𝒞,
    satrel_under S table hok hAg hp hk hr hρ hall hAr (S' := withObl σA Γ) hτ hcu⟩⟩

/-- **The obligation of a caused `since` let** (`0 ∈ I`): its clauses cause the right side, where the let does not hold yet. -/
theorem let_obl_since_cau (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hAg : AggArity S l) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} (hP : P (withObl σA Γ))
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
    (htpIn : ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpv i])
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
    (hτ : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o')
    {sg : Efc.Sig} {r : Enf.LetRecipe} {d : Enf.Deriv} {cs : List Enf.Clause}
    {p : Enf.LetPart} (hpp : r.parts = [p])
    (hx : r.extra = some (Enf.negF (Enf.mkF (.pred r.name (r.args.map fun a => Enf.dummyVar a.1)))))
    (hreb : Enf.rebuildLet sg r d = some cs)
    (hcs : ∀ cl ∈ cs, cl ∈ tnf.clauses.drop tnf.mainCount)
    (hctx : ctx = { sg, b := p.b, allowTable := p.allowTable, held := p.held }) (hm : m = p.m)
    (ht : p.t = .cau)
    {Γ₀ : Set (Obl S.voc)} (H : Hyp P Γ₀ N p.m) (hpl : p.body.plain = true) {φf φg : UFormula S.voc}
    (hφ : formula N p.body = some φg) (hinjV : Set.InjOn N.var (Vs p.body))
    {I : Paper.Interval} (hI : 0 ∈ I)
    {ob : Obl S.voc} (hob : ob ∈ Γ) (he1 : ob.1 = N.ev r.name)
    (hn : ob.2.1 = N.ev s!"Cau_{r.name}") (hsg : ob.2.2 = .plus)
    (hnd : (r.args.map fun a => N.var a.1).Nodup)
    (hlen : S.voc.ι ob.2.1 = (r.args.map fun a => N.var a.1).length)
    (hfv : (UFormula.since I φf φg).fv ⊆ {x | x ∈ r.args.map fun a => N.var a.1})
    (hcl : Clean (UFormula.since I φf φg) {x | x ∈ r.args.map fun a => N.var a.1})
    (hmean : LetMeansFor (withObl σA Γ) ob.2.2 ob.1 (r.args.map fun a => N.var a.1) (UFormula.since I φf φg)) :
    LetObl (withObl σA Γ) σA (dlI _ Cau Sup hρ hall) Γ₀ P ob := by
  subst hctx hm
  obtain ⟨cs0, hrep, rfl⟩ := rebuild_onex hpp hx hreb
  obtain ⟨-, 𝒞, hrw, C, hC𝒞, hcov⟩ := replay_sound H _ d p.t p.body cs0 φg hrep hpl hφ hinjV
  rw [ht, modeOf_C rfl] at hrw
  have hrw' : Rw Γ₀ P (Mode.ofSign ob.2.2) (UFormula.since I φf φg) 𝒞 := by
    rw [hsg]; exact .sinceC0 hI hrw
  have hxf : formula (S := S) N (Enf.negF (Enf.mkF (.pred r.name (r.args.map fun a => Enf.dummyVar a.1)))) =
      some (.neg (.pred (N.ev r.name) ((r.args.map fun a => N.var a.1).map Term.var))) := by
    have := request_formula (S := S) (N := N) r.name r.args
    simp only [Enf.negF, Enf.mkF, formula, form] at this ⊢
    rw [this]; rfl
  have hxp : (Enf.negF (Enf.mkF (.pred r.name (r.args.map fun a => Enf.dummyVar a.1)))).plain = true := by
    simp [Enf.negF, Enf.mkF, Efc.F.plain, Efc.Form.plain]
  have hcu := covered_let_x S table hok hr hF hp hk hAr hN hC hid hσ hP hlr hobk hsfr hha hsup hΓ hΓl har hinj hinj'
    hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hexd (n := s!"Cau_{r.name}") (args := r.args) hxp hxf
    (cs0 := cs0.map (renCl p.m))
    (fun cl0 h0 => hcs _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨cl0, h0, by rw [guardLetClause_eq, ht]; rfl⟩, rfl⟩))
    (fun i w => Logic.Pending (withObl σA Γ) ob (r.args.map fun a => N.var a.1) i w)
    (fun i w hpd hsat => by
      unfold Logic.Pending at hpd; rw [hsg] at hpd
      exact hpd (by rw [he1]; obtain ⟨ds, hds, hev⟩ := hsat; exact ⟨ds, evalList_mapVar hds, hev⟩))
    (covers_fix hcov H.ren)
  refine let_obl_of_cu S table hok hr hAg hp hk hAr hτ hdis hfun hob hnd hlen hfv hcl hmean hrw' hC𝒞 ?_
  rw [hn]; exact hcu

/-- **The obligation of a suppressed `since` let** with two parts: its clauses suppress both sides, where the let holds. -/
theorem let_obl_since_sup0 (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hAg : AggArity S l) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} (hP : P (withObl σA Γ))
    {tnf : Enf.TNFormula} {pg : EF.Program} {known : List String}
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
    (hrule : ∀ {ctx : Enf.Ctx} {m : Enf.LetMap}, ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ {lf : LEff S.voc}, EffCorr N ctx m e lf →
      ∃ trig labelOf r rd, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
        RuleRef M σA (EF.guardObligation known r) rd ∧ rd ∈ pg.rules ∧
        ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
          (cr.when = .now → rd.validate = none))
    (hS : ∀ r ∈ pg.rules, ∀ i, SameAt M σA σP i (EF.clauseNames r.trigger))
    (htpIn : ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpv i])
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hev : ∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
      ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = M.rel n →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hexd : ∀ {ctx : Enf.Ctx} {m : Enf.LetMap} {e : Enf.Effect} {hh : Enf.Held} {lf : LEff S.voc} {rd : EF.RuleDef} {cr : Core.Rule},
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
    (hτ : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o')
    {sg : Efc.Sig} {r : Enf.LetRecipe} {d : Enf.Deriv} {cs : List Enf.Clause}
    {p1 p2 : Enf.LetPart} (hpp : r.parts = [p1, p2])
    (hx : r.extra = some (Enf.mkF (.pred r.name (r.args.map fun a => Enf.dummyVar a.1))))
    (hreb : Enf.rebuildLet sg r d = some cs)
    (hcs : ∀ cl ∈ cs, cl ∈ tnf.clauses.drop tnf.mainCount)
    (ht1 : p1.t = .sup) (ht2 : p2.t = .sup)
    {Γ₀ : Set (Obl S.voc)} (H1 : Hyp P Γ₀ N p1.m) (H2 : Hyp P Γ₀ N p2.m)
    (hpl1 : p1.body.plain = true) (hpl2 : p2.body.plain = true) {φf φg : UFormula S.voc}
    (hφ1 : formula N p1.body = some φf) (hφ2 : formula N p2.body = some φg)
    (hinj1 : Set.InjOn N.var (Vs p1.body)) (hinj2 : Set.InjOn N.var (Vs p2.body)) {I : Paper.Interval}
    {ob : Obl S.voc} (hob : ob ∈ Γ) (he1 : ob.1 = N.ev r.name)
    (hn : ob.2.1 = N.ev s!"Sup_{r.name}") (hsg : ob.2.2 = .minus)
    (hnd : (r.args.map fun a => N.var a.1).Nodup)
    (hlen : S.voc.ι ob.2.1 = (r.args.map fun a => N.var a.1).length)
    (hfv : (UFormula.since I φf φg).fv ⊆ {x | x ∈ r.args.map fun a => N.var a.1})
    (hcl : Clean (UFormula.since I φf φg) {x | x ∈ r.args.map fun a => N.var a.1})
    (hmean : LetMeansFor (withObl σA Γ) ob.2.2 ob.1 (r.args.map fun a => N.var a.1) (UFormula.since I φf φg)) :
    LetObl (withObl σA Γ) σA (dlI _ Cau Sup hρ hall) Γ₀ P ob := by
  obtain ⟨d1, d2, cs1, cs2, rfl, hrep1, hrep2, rfl⟩ := rebuild_twox hpp hx hreb
  obtain ⟨-, 𝒞₁, hrw1, C₁, hC₁, hcov1⟩ := replay_sound H1 _ d1 p1.t p1.body cs1 φf hrep1 hpl1 hφ1 hinj1
  obtain ⟨-, 𝒞₂, hrw2, C₂, hC₂, hcov2⟩ := replay_sound H2 _ d2 p2.t p2.body cs2 φg hrep2 hpl2 hφ2 hinj2
  rw [ht1, modeOf_S rfl] at hrw1
  rw [ht2, modeOf_S rfl] at hrw2
  have hrw' : Rw Γ₀ P (Mode.ofSign ob.2.2) (UFormula.since I φf φg) (tensor 𝒞₁ 𝒞₂) := by
    rw [hsg]; exact .sinceS0 hrw1 hrw2
  have hxf := request_formula (S := S) (N := N) r.name r.args
  have hxp : (Enf.mkF (.pred r.name (r.args.map fun a => Enf.dummyVar a.1))).plain = true := by
    simp [Enf.mkF, Efc.F.plain, Efc.Form.plain]
  have hΨ : ∀ i w, Logic.Pending (withObl σA Γ) ob (r.args.map fun a => N.var a.1) i w →
      (UFormula.pred (N.ev r.name) ((r.args.map fun a => N.var a.1).map Term.var)).sat (withObl σA Γ) w i := by
    intro i w hpd
    unfold Logic.Pending at hpd; rw [hsg] at hpd
    obtain ⟨ds, hds, hev⟩ := hpd
    rw [he1] at hev
    exact ⟨ds, evalList_varsMap hds, hev⟩
  have hcu1 := covered_let_x S table hok hr hF hp hk hAr hN hC hid hσ hP hlr hobk hsfr hha hsup hΓ hΓl har hinj hinj'
    hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hexd (n := s!"Sup_{r.name}") (args := r.args) hxp hxf
    (cs0 := cs1.map (renCl p1.m))
    (fun cl0 h0 => hcs _ (List.mem_map.2 ⟨_, List.mem_append_left _
      (List.mem_map.2 ⟨cl0, h0, by rw [guardLetClause_eq, ht1]; rfl⟩), rfl⟩))
    _ hΨ (covers_fix hcov1 H1.ren)
  have hcu2 := covered_let_x S table hok hr hF hp hk hAr hN hC hid hσ hP hlr hobk hsfr hha hsup hΓ hΓl har hinj hinj'
    hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hexd (n := s!"Sup_{r.name}") (args := r.args) hxp hxf
    (cs0 := cs2.map (renCl p2.m))
    (fun cl0 h0 => hcs _ (List.mem_map.2 ⟨_, List.mem_append_right _
      (List.mem_map.2 ⟨cl0, h0, by rw [guardLetClause_eq, ht2]; rfl⟩), rfl⟩))
    _ hΨ (covers_fix hcov2 H2.ren)
  refine let_obl_of_cu S table hok hr hAg hp hk hAr hτ hdis hfun hob hnd hlen hfv hcl hmean hrw'
    ⟨C₁, hC₁, C₂, hC₂, rfl⟩ ?_
  rw [hn]; exact fun c hc => hc.elim (hcu1 c) (hcu2 c)

/-- **The obligation of a suppressed `since` let** with `0 ∉ I`: its clauses suppress the left side, where the let holds. -/
theorem let_obl_since_sup (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hAg : AggArity S l) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} (hP : P (withObl σA Γ))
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
    (htpIn : ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpv i])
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
    (hτ : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o')
    {sg : Efc.Sig} {r : Enf.LetRecipe} {d : Enf.Deriv} {cs : List Enf.Clause}
    {p : Enf.LetPart} (hpp : r.parts = [p])
    (hx : r.extra = some (Enf.mkF (.pred r.name (r.args.map fun a => Enf.dummyVar a.1))))
    (hreb : Enf.rebuildLet sg r d = some cs)
    (hcs : ∀ cl ∈ cs, cl ∈ tnf.clauses.drop tnf.mainCount)
    (hctx : ctx = { sg, b := p.b, allowTable := p.allowTable, held := p.held }) (hm : m = p.m)
    (ht : p.t = .sup)
    {Γ₀ : Set (Obl S.voc)} (H : Hyp P Γ₀ N p.m) (hpl : p.body.plain = true) {φf φg : UFormula S.voc}
    (hφ : formula N p.body = some φf) (hinjV : Set.InjOn N.var (Vs p.body))
    {I : Paper.Interval} (hI : 0 ∉ I)
    {ob : Obl S.voc} (hob : ob ∈ Γ) (he1 : ob.1 = N.ev r.name)
    (hn : ob.2.1 = N.ev s!"Sup_{r.name}") (hsg : ob.2.2 = .minus)
    (hnd : (r.args.map fun a => N.var a.1).Nodup)
    (hlen : S.voc.ι ob.2.1 = (r.args.map fun a => N.var a.1).length)
    (hfv : (UFormula.since I φf φg).fv ⊆ {x | x ∈ r.args.map fun a => N.var a.1})
    (hcl : Clean (UFormula.since I φf φg) {x | x ∈ r.args.map fun a => N.var a.1})
    (hmean : LetMeansFor (withObl σA Γ) ob.2.2 ob.1 (r.args.map fun a => N.var a.1) (UFormula.since I φf φg)) :
    LetObl (withObl σA Γ) σA (dlI _ Cau Sup hρ hall) Γ₀ P ob := by
  subst hctx hm
  obtain ⟨cs0, hrep, rfl⟩ := rebuild_onex hpp hx hreb
  obtain ⟨-, 𝒞, hrw, C, hC𝒞, hcov⟩ := replay_sound H _ d p.t p.body cs0 φf hrep hpl hφ hinjV
  rw [ht, modeOf_S rfl] at hrw
  have hrw' : Rw Γ₀ P (Mode.ofSign ob.2.2) (UFormula.since I φf φg) 𝒞 := by
    rw [hsg]; exact .sinceS hI hrw
  have hxf := request_formula (S := S) (N := N) r.name r.args
  have hxp : (Enf.mkF (.pred r.name (r.args.map fun a => Enf.dummyVar a.1))).plain = true := by
    simp [Enf.mkF, Efc.F.plain, Efc.Form.plain]
  have hcu := covered_let_x S table hok hr hF hp hk hAr hN hC hid hσ hP hlr hobk hsfr hha hsup hΓ hΓl har hinj hinj'
    hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hexd (n := s!"Sup_{r.name}") (args := r.args) hxp hxf
    (cs0 := cs0.map (renCl p.m))
    (fun cl0 h0 => hcs _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨cl0, h0, by rw [guardLetClause_eq, ht]; rfl⟩, rfl⟩))
    (fun i w => Logic.Pending (withObl σA Γ) ob (r.args.map fun a => N.var a.1) i w)
    (fun i w hpd => by
      unfold Logic.Pending at hpd; rw [hsg] at hpd
      obtain ⟨ds, hds, hev⟩ := hpd
      rw [he1] at hev
      exact ⟨ds, evalList_varsMap hds, hev⟩)
    (covers_fix hcov H.ren)
  refine let_obl_of_cu S table hok hr hAg hp hk hAr hτ hdis hfun hob hnd hlen hfv hcl hmean hrw' hC𝒞 ?_
  rw [hn]; exact hcu


/-- Enforcing `φ` causes `once I φ` when `0 ∈ I`. -/
theorem once_lift {Γ₀ : Set (Obl S.voc)} {P : Paper.Str S.voc.toSignature → Prop} {I : Paper.Interval}
    (hI : 0 ∈ I) {φ : UFormula S.voc} {𝒞 : Logic.CSet S.voc} (h : Rw Γ₀ P .C φ 𝒞) :
    Rw Γ₀ P .C (UFormula.since I .top φ) 𝒞 := .sinceC0 hI h

/-- **An obligation the engine never asks** needs nothing of its let. -/
theorem let_obl_never {σA : Str S.voc.toSignature} {Γ : Set (Obl S.voc)} {Γ₀ : Set (Obl S.voc)}
    {P : Paper.Str S.voc.toSignature → Prop} {dl : ℕ → ℕ} {ob : Obl S.voc} (hob : ob ∈ Γ)
    (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o')
    (hna : NeverAsked σA ob) : LetObl (withObl σA Γ) σA dl Γ₀ P ob :=
  ⟨withObl_askedIn hob hdis hfun, .inl hna⟩

end EnfflashVerified
