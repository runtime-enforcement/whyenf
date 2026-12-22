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
    (hΓ : ∀ o ∈ Γ, ∃ x, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hΓl : ∀ x ∈ tnf.letNames, (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ)
    (har : ∀ x, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (hinj : ∀ a x, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a x, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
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
      ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
      ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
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
    (hE : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e ∈ φ.names →
      (ev ∈ σA.D i ↔ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i))
    (hEo : ∀ e ∈ φ.names, ∀ o ∈ Γ, e ≠ o.2.1)
    (hlets : ∃ obs : List (Obl S.voc), Γ = {o | o ∈ obs} ∧ ∀ k (hk : k < obs.length),
      LetObl (withObl σA Γ) σA (dlI _ Cau Sup hρ hall) {o | o ∈ obs.take k} P obs[k]) :
    ∃ (S' : Paper.Str S.voc.toSignature) (E : Set S.voc.ℰ) (Γ' : Set (Obl S.voc))
      (P' : Paper.Str S.voc.toSignature → Prop) (𝒞 : Logic.CSet S.voc) (C : Set (LClause S.voc)),
      AgreesOS S _ Cau Sup hρ hall S' E ∧ φ.names ⊆ E ∧ OblSem S' Γ' ∧ P' S' ∧ Rw Γ' P' .C φ 𝒞 ∧ C ∈ 𝒞 ∧
      Covered S (readback S l prog kinds ws tpv) Cau Sup hρ hall S' C := by
  obtain ⟨-, 𝒞, hrw, C, hC𝒞, hcov⟩ := replay_sound H ctx d .cau f _ φ hrep hpl hφ hinjV
  rw [modeOf_C rfl] at hrw
  obtain ⟨obs, hobs, hko⟩ := hlets
  have hos : OblSem (withObl σA Γ) Γ := by
    have := oblsem_list hP obs hko
    rwa [← hobs] at this
  refine ⟨withObl σA Γ, φ.names, Γ, P, 𝒞, C, ⟨by rw [withObl_τ, hτ], fun i ev he =>
    (withObl_agree (hEo ev.e he)).trans (hE i ev he)⟩, subset_rfl, hos, hP, hrw, hC𝒞, ?_⟩
  exact covered_main S table hok hr hF hp hk hAr hN hC hid hσ hP hchk hobk hsfr hha hsup hΓ hΓl har hinj hinj'
    hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hexd hcov

/-- **A let's obligation, from the recipe of its clauses** (one part, no filter conjunct). -/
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
    (hΓ : ∀ o ∈ Γ, ∃ x, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hΓl : ∀ x ∈ tnf.letNames, (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ)
    (har : ∀ x, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (hinj : ∀ a x, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a x, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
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
      ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
      ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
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
    {Γ₀ : Set (Obl S.voc)} (H : Hyp P Γ₀ N p.m) (hpl : p.body.plain = true) {body : UFormula S.voc}
    (hφ : formula N p.body = some body) (hinjV : Set.InjOn N.var (Vs p.body))
    {ob : Obl S.voc} (hob : ob ∈ Γ)
    (hn : ob.2.1 = N.ev (if Enftype.isCausable p.t then s!"Cau_{r.name}" else s!"Sup_{r.name}"))
    (hsg : Mode.ofSign ob.2.2 = modeOf p.t)
    (hnd : (r.args.map fun a => N.var a.1).Nodup)
    (hlen : S.voc.ι ob.2.1 = (r.args.map fun a => N.var a.1).length)
    (hfv : body.fv ⊆ {x | x ∈ r.args.map fun a => N.var a.1})
    (hcl : Clean body {x | x ∈ r.args.map fun a => N.var a.1})
    (hmean : LetMeans (withObl σA Γ) ob.1 (r.args.map fun a => N.var a.1) body) :
    LetObl (withObl σA Γ) σA (dlI _ Cau Sup hρ hall) Γ₀ P ob := by
  subst hctx hm
  obtain ⟨-, 𝒞, hrw, C, hC𝒞, cs1, hcov, hsh⟩ := recipe_covers hpp hx hreb H hpl hφ hinjV
  rw [← hsg] at hrw
  exact let_obl S table hok hr hAg hF hp hk hAr hN hC hid hσ hP hlr hobk hsfr hha hsup hΓ hΓl har hinj hinj'
    hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hexd hτ hdis hfun hob hn hnd hlen hfv hcl hmean hrw hC𝒞
    (fun cl0 h0 => hcs _ (hsh cl0 h0)) hcov

end EnfflashVerified
