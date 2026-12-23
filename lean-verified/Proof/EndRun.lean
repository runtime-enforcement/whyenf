/-
  **The end theorem with the derivation of each run**: `readback_sound_compiled` with its
  per-run premise given by `run_derivation` (C3) on the clauses that `compileFront` rebuilt. The
  formula replayed is that of the front end's output (`linkOk`, `link_formula`, `link_inj`), and
  the static checks of `compile` (`compile_reserved`) and the replay (`checked_main`) are
  discharged. What remains is stated per run: the structure `σA` and its obligations `Γ`, and the
  global facts of the loaded program that `covered_main` and the lets' obligations use.
-/
import Proof.EndFront
import Proof.Compiler.Top
import Proof.Compiler.LetObls
import Proof.Future.Nil
import Proof.Compiler.LetVars
import Proof.Compiler.CompileRef
import Proof.Front.Link

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Trace
  Logic LoadProof Front
open EnfflashCore.Ext

theorem identVar_liftN {N : Names String V} : IdentVar (liftN N) := by
  intro x y e; show N.var x.1 = N.var y.1; rw [e]

section main
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}

variable (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
  (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
  (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
  (hι : Typed S l) {Cau Sup : Set U32} (hcs : CauSup l Cau Sup)
include hok hA hp hk hflow hstab hι hcs

/-- **The program read back is a sound enforcer of the formula given to `lformulaChecked`**:
    `readback_sound_compiled`, with the derivation of each run from `run_derivation`. -/
theorem readback_sound_run (hr : Efc.Check.ruleOk l = true) (Adm : Paper.Trace S.voc.toSignature → Prop)
    {N : Names String V} {mo : Bool} {f0 : Efc.TyFormula} {tnf : Efc.Enf.TNFormula}
    (hvar : Front.VarInj N {x | x ∈ (Efc.frontNames false mo f0).1})
    (hev : EvInj N {e | e ∈ (Efc.frontNames false mo f0).2 ∨ e ∈ (Efc.EF.letPols tnf).map (·.1)})
    {lf : Efc.LFormula Efc.TVar} (hlf : Efc.lformulaChecked false mo f0 = .ok lf)
    {sg : Efc.Sig} {py : Option String} {tnf' : Efc.Enf.TNFormula} {pg : Efc.EF.Program}
    (hcf : Efc.EF.compileFront sg py lf tnf = .ok pg) (hrv : EF.revalidate sg tnf true = .ok tnf')
    {b : Span} {allowTable : Bool} {held : List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some ((b, allowTable, held), m, f, d))
    {φ : UFormula S.voc} (hφ : formula (liftN N) f0 = some φ)
    (harl : ∀ d ∈ lf.lets, S.voc.ι (N.ev d.name) = d.args.length)
    (hn : ∀ e ∈ φ.names, (∀ d ∈ lf.lets, N.ev d.name ≠ e) → e ∈ plainEvents (readback S l prog kinds ws tpv))
    (hLN : ∀ d ∈ lf.lets, N.ev d.name ∉ Cau)
    (hAdm : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ d ∈ lf.lets, ev.e ≠ N.ev d.name)
    (hAr : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hadm : Adm ρ)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {M : EFNames V} (hF : FunTyped S l) (hN : DomOk (liftN N)) (hC : Compat M (liftN N))
    (har : ∀ x ∈ tnf'.letNames, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (har' : ∀ x ∈ tnf'.letNames, S.voc.ι (N.ev ("Sup_" ++ x)) = S.voc.ι (N.ev x))
    (hextra : EF.extraOk lf tnf' = true)
    (hdisL : ∀ o ∈ letObls (S := S) N tnf'.letNames, ∀ o' ∈ letObls (S := S) N tnf'.letNames, o.1 ≠ o'.2.1)
    (hfunL : ∀ o ∈ letObls (S := S) N tnf'.letNames, ∀ o' ∈ letObls (S := S) N tnf'.letNames,
      o.2.1 = o'.2.1 → o = o')
    {Xs : Set String} (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    {known : List String} {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (h0 : l.prog.excuses[0]? = some [])
    {Q : Str S.voc.toSignature → Prop}
    (hrule : ∀ σA : Str S.voc.toSignature, Q σA → ∀ cl ∈ tnf'.clauses, ∀ e ∈ cl.effects, ∀ {lfe : LEff S.voc}
      {ctx : Enf.Ctx} {m' : Enf.LetMap}, EffCorr (liftN N) ctx m' e lfe →
      ∃ trig labelOf r rd, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
        RuleRef M σA (EF.guardObligation known r) rd ∧ rd ∈ pg.rules ∧
        ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
          (cr.when = .now → rd.validate = none))
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hrun : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hadm : Adm ρ)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      ∃ (σA σP : Str S.voc.toSignature) (Γ : Set (Obl S.voc)) (P : Str S.voc.toSignature → Prop),
        Q σA ∧ CmpOk M (liftN N) σA ∧ P (withObl σA Γ) ∧
        (∀ {e : Enf.Effect} {hh : Enf.Held} {lfe : LEff S.voc} {rd : EF.RuleDef} {cr : Core.Rule},
          EF.Effect.held e = some hh → EffCorr (liftN N) { sg, b, allowTable, held } m e lfe →
          RuleOf s0 sf l.prog.excuses rd cr → EffRule M σA known pg tnf' e rd →
      ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
      ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
      (∀ n ∈ Efc.Load.firstNums cr.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
      ∀ N', (whenBack er.when).1 = some N' → ∀ j n v, v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v j →
        j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N') →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N')) v →
          lfe.xi.sat (withObl σA Γ) v j) ∧
        (∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x)) ∧
        (∀ x ∈ tnf'.letNames, (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ) ∧
        Reord M sf.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) ∧
        (∀ r ∈ pg.rules, ∀ i, SameAt M σA σP i (EF.clauseNames r.trigger)) ∧
        (TpUsed tnf' → ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpv i]) ∧
        (∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
          ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = M.rel n →
            (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i)) ∧
        Hyp P Γ (liftN N) m ∧ σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ ∧
        (∀ i (ev : Paper.Event S.voc.toSignature), ev.e ∈ φ.names → (∀ d ∈ lf.lets, N.ev d.name ≠ ev.e) →
          (ev ∈ σA.D i ↔ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i)) ∧
        (∀ e ∈ φ.names, (∀ d ∈ lf.lets, N.ev d.name ≠ e) → ∀ o ∈ Γ, e ≠ o.2.1) ∧
        Γ = {o | o ∈ letObls (S := S) N tnf'.letNames} ∧
        (∀ x ∈ tnf'.letNames, ∀ b : Bool, ¬ Raised tnf' x b →
          NeverAsked σA (if b then cauObl (S := S) N x else supObl N x)) ∧
        ∀ d ∈ lf.lets, ∀ B, formula (liftN N) d.body = some B →
          ((d.name, true) ∈ Efc.EF.letPols tnf →
            LetMeansFor (withObl σA Γ) .minus (N.ev d.name) (d.args.map ((liftN N).var ·.1)) B) ∧
          ((d.name, false) ∈ Efc.EF.letPols tnf →
            LetMeansFor (withObl σA Γ) .plus (N.ev d.name) (d.args.map ((liftN N).var ·.1)) B)) :
    SoundEnforcer (readback S l prog kinds ws tpv) Cau Sup Adm φ := by
  obtain ⟨hlk, -, -, hcc⟩ := compileFront_spec hcf
  obtain ⟨c', m', f', d', hmr', hbeq, hplf, hone, hfvars, hlinks⟩ := linkOk_spec hlk
  rw [hmr] at hmr'
  simp only [Option.some.injEq, Prod.mk.injEq] at hmr'
  obtain ⟨-, rfl, rfl, rfl⟩ := hmr'
  obtain ⟨tnf2, hrv2, hcomp, -, -, -, -, -, hmr0, -, ⟨b2, at2, he2, m2, f2, d2, hmr2, hrep⟩, hnn, hlo, hon, -, -,
    hobr, hrbd, hlhf, -, -, hlc, lcs, hlcs, hdrop⟩ := checked_main hcc
  rw [hrv] at hrv2; cases hrv2
  rw [hmr] at hmr2
  simp only [Option.some.injEq, Prod.mk.injEq] at hmr2
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hmr2
  obtain ⟨-, hchk, hha, hobk, hsfr, hsup, hlr⟩ := compile_reserved hcomp
  have hmrT : tnf'.mainReplay = some ((b, allowTable, held), m, f, d) := hmr0.trans hmr
  have hrf := compileFront_recipes hcf hrv
  obtain ⟨L, φL, hLB, hφL, -, -⟩ := front_sound hvar (fun a ha b' hb => hev a (.inl ha) b' (.inl hb)) hlf hφ (fun d hd _ => harl d hd)
  have hinjR : ∀ r dr p, (r, dr) ∈ tnf'.letChecks → p ∈ r.parts → Set.InjOn (liftN N).var (Vs p.body) := by
    intro r dr p hrd hp
    obtain ⟨ho, d0, hd0, -, hv⟩ := (recipesFrontOk_spec hrf).2.2 r dr hrd p hp
    refine link_inj hvar (fun x hx => ?_) ho
    rcases hv x hx with h | ⟨a, ha, rfl⟩
    · exact ((frontNames_lf hlf).2.1 d0 hd0).1 x h
    · exact ((frontNames_lf hlf).2.1 d0 hd0).2 a ha
  obtain ⟨-, -, -, hout⟩ := lformulaChecked_eq hlf
  simp only [Efc.frontOutOk, Bool.and_eq_true] at hout
  have hpl0 : lf.formula.plain = true := hout.1.1.1.2
  have hfeq : formula (S := S) (liftN N) lf.formula = formula (liftN N) f := link_formula hN hbeq hpl0
  refine readback_sound_compiled S table hok hA hp hk stable hflow O hstab hι hcs hr Adm hvar hev hlf hcf hφ (fun d hd _ => harl d hd)
    hn hLN hAdm hAr ?_
  intro φ' hφ' ρ hρ hadm hall
  have hφf : formula (S := S) (liftN N) f = some φ' := hfeq ▸ hφ'
  obtain ⟨σA, σP, Γ, P, hQ, hσ, hP, hexd, hΓ, hΓl, hR, hS, htpIn, hevs, H, hτ, hE, hEo, hΓeq, hna, hmean⟩ :=
    hrun hρ hadm hall
  have hL : ∀ r dr ld, (r, dr) ∈ tnf'.letChecks → AMap.find m r.name = some ld →
      r.name ∈ tnf'.letNames → ∀ b : Bool, Raised tnf' r.name b →
      let ob : Obl S.voc := if b then cauObl N r.name else supObl N r.name
      ∃ body : UFormula S.voc, formula (liftN N) ld.body = some body ∧
      (ld.args.map fun a => (liftN N).var a.1).Nodup ∧
      S.voc.ι ob.2.1 = (ld.args.map fun a => (liftN N).var a.1).length ∧
      body.fv ⊆ {x | x ∈ ld.args.map fun a => (liftN N).var a.1} ∧
      Clean body {x | x ∈ ld.args.map fun a => (liftN N).var a.1} ∧
      LetMeansFor (withObl σA Γ) ob.2.2 ob.1 (ld.args.map fun a => (liftN N).var a.1) body := by
    intro r dr ld hrd hld hxr b hRb
    obtain ⟨c, hc, e, he, n, hn, hs⟩ := hRb
    have hop := oblPols_mem hc he hn hxr b hs
    obtain ⟨hpol, d0, hd0, hdn⟩ := (recipesFrontOk_spec hrf).1 _ hop
    simp only at hdn
    obtain hz := extraOk_spec hextra hop hd0 hdn
    obtain ⟨ld', hld', hdb, hdpl, hda, -⟩ := hlinks d0 hd0
    rw [hdn, hld] at hld'
    cases hld'
    obtain ⟨B, hB, hBL⟩ := letsB_mem hLB d0 hd0
    have hnames := (frontNames_lf hlf).2.1 d0 hd0
    have hmap : d0.args.map (fun a => (liftN N).var a.1) = (d0.args.map (·.1.1)).map N.var := by
      simp [List.map_map, Function.comp_def, liftN]
    refine ⟨B, (formula_beq hN _ _ hdb hdpl).symm.trans hB, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hda, hmap]
      refine ((recipesFrontOk_spec hrf).2.1 d0 hd0).map_on fun x hx y hy e => hvar x ?_ y ?_ e
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hnames.2 a ha
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; exact hnames.2 a ha
    · rw [hda, List.length_map, ← harl d0 hd0, hdn]
      cases b
      · exact har' _ hxr
      · exact har _ hxr
    · rw [hda]; exact fv_args hB hz
    · rw [hda]; exact (front_clean hvar hlf hLB hφL).2 _ hBL
    · rw [hda]
      cases b
      · have := (hmean d0 hd0 B hB).1 (by rw [hdn]; exact hpol)
        rw [hdn] at this; exact this
      · have := (hmean d0 hd0 B hB).2 (by rw [hdn]; exact hpol)
        rw [hdn] at this; exact this
  have hfunΓ : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o' :=
    fun o ho o' ho' => hfunL o (by rw [hΓeq] at ho; exact ho) o' (by rw [hΓeq] at ho'; exact ho')
  have hlets := lets_obl_all S table hok hr hA hF hp hk (hAr hρ hadm hall) hN hC identVar_liftN hσ (Fs := []) (by simpa only [Future.withFut_nil] using hP) (Future.rel_nil hfunΓ) (fun _ h => by cases h)
    (hsigT := Future.sigT_nil S) (hoccL := Future.occLet_nil S _) (heffA := Future.effAll_nil S _ _) hlr hobk hsfr
    hha hsup hΓ hΓl har hinj hinj' hok0 hoksf hAg hR h0
    (fun cl hcl e he _ hc => hrule σA hQ cl hcl e he hc) hS htpIn hsv hevs hlhf hτ
    (fun o ho o' ho' => hdisL o (by rw [hΓeq] at ho; exact ho) o' (by rw [hΓeq] at ho'; exact ho'))
    (fun o ho o' ho' => hfunL o (by rw [hΓeq] at ho; exact ho) o' (by rw [hΓeq] at ho'; exact ho'))
    (N0 := N) rfl hΓeq (hlc ▸ hlcs) hdrop hmrT hrbd hobr hnn hlo hon hinjR
    (fun r dr ld h1 h2 h3 b h4 => by simpa only [Future.withFut_nil] using hL r dr ld h1 h2 h3 b h4) hna
  have hrule' : ∀ cl ∈ tnf'.clauses, ∀ e ∈ cl.effects, ∀ {lfe : LEff S.voc},
      EffCorr (liftN N) { sg, b, allowTable, held } m e lfe →
      ∃ trig labelOf r rd, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
        RuleRef M σA (EF.guardObligation known r) rd ∧ rd ∈ pg.rules ∧
        ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
          (cr.when = .now → rd.validate = none) := by
    intro cl hcl e he lfe hc
    exact hrule σA hQ cl hcl e he hc
  obtain ⟨S', E, Γ', P', 𝒞, C, hOS, hE0, hob, hP', hrw, hC𝒞, hcov, rfl⟩ :=
    run_derivation S table hok hr hF hp hk (hAr hρ hadm hall) hN hC identVar_liftN hσ (Fs := []) (by simpa only [Future.withFut_nil] using hP) (Future.rel_nil hfunΓ) (fun _ h => by cases h)
    (hsigT := Future.sigT_nil S) (hoccM := Future.occMain_nil S _) (hoccL := Future.occLet_nil S _)
    (heffA := Future.effAll_nil S _ _) hchk hobk hsfr hha hsup
      hΓ hΓl har hinj hinj' hok0 hoksf hAg hR h0 hrule' hS htpIn hsv hevs
      (fun {_ _ _ _ _} he hc hro hER {_} k hl hx Vs hb hfn N' hw j n v hv hs hj ht ha =>
        hexd he hc hro hER k hl hx Vs hb hfn N' hw j n v hv hs hj ht ha)
      hrep (by simpa using (show f.plain = true from hplf)) hφf (link_inj hvar (fun x hx => (frontNames_lf hlf).1 x (hfvars x hx)) hone) H hτ
      (E0 := {e | e ∈ φ.names ∧ ∀ d ∈ lf.lets, N.ev d.name ≠ e})
      (fun i ev he => hE i ev he.1 he.2) (fun e he o ho => hEo e he.1 he.2 o ho) (fun _ _ _ h => by cases h) hlets
  exact ⟨_, E, Γ', P', 𝒞, C, hOS, fun e he hn => hE0 ⟨he, hn⟩, hob, hP', hrw, hC𝒞, hcov, by simpa only [Future.withFut_nil] using hmean⟩

end main

end EnfflashVerified
