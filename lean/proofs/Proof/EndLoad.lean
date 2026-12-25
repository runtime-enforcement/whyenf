/-
  **The end theorem on the loaded program** (`readback_sound_loaded`): `readback_sound_run`
  (`EndRun.lean`) with the rule of each effect taken from the compiled and loaded program
  (`clause_rule`). The loader's states are those of its run (`loadGo`) and the guard names those
  of `compile` (`compileStages`); `hok0`, `hoksf`, `h0` and `hrule` are no longer assumed.
-/
import Proof.EndRun
import Proof.Compiler.RuleDropped
import Proof.Compiler.NamesM
import Proof.Compiler.Top
import Proof.Compiler.CompileRef
import Proof.Front.Link
import Spec.Env

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Trace
  Logic LoadProof Front
open EnfflashCore.Ext

/-- **Constants equal for `Dom.beq` have one value**, if floats with the same bits are equal
    (Lean's `Float` is opaque: this is an assumption on its model). -/
theorem domOk_namesOf (M : EFNames V) {ops : List Core.Operator} (hfloat : ∀ a b : Float, a.toBits = b.toBits → a = b) :
    DomOk (namesOf M ops) := by
  intro a b h
  show M.val (EF.domToEf a) = M.val (EF.domToEf b)
  cases a <;> cases b <;> simp [Efc.Dom.beq] at h
  · subst h; rfl
  · subst h; rfl
  · rw [hfloat _ _ h]

theorem liftN_strNames (M : EFNames V) {ops : List Core.Operator} : liftN (strNames M ops) = namesOf M ops := rfl

section main
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}

variable (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
  (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
  (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
  (hι : Typed S l) {Cau Sup : Set U32} (hcs : CauSup l Cau Sup)
include hok hA hp hk hflow hstab hι hcs

/-- **The loaded program is a sound enforcer of the formula given to `lformulaChecked`**:
    `readback_sound_run` with the rules of the effects from the compiled and loaded program
    (`clause_rule`): the loader's states and the obligations' guard names are those of the
    loader and of `compile` (`loadGo`, `compileStages`), and what is asked is that the names of
    what `compile` makes get distinct numbers (`hNI`) and, per run, that the rows of the lets
    compression drops come from their clause. -/
theorem readback_sound_loaded (hr : Efc.Check.ruleOk l = true) (Adm : Paper.Trace S.voc.toSignature → Prop)
    {N : Names String V} {fs mo : Bool} {f0 : Efc.TyFormula} {tnf : Efc.Enf.TNFormula}
    (hvar : Front.VarInj N {x | x ∈ (Efc.frontNamesAt fs mo f0).1}) (hfl : ∀ a b : Float, a.toBits = b.toBits → a = b)
    (hev : EvInj N {e | e ∈ (Efc.frontNamesAt fs mo f0).2 ∨ e ∈ (Efc.EF.letPols tnf).map (·.1)})
    {lf : Efc.LFormula Efc.TVar} (hlf : Efc.lformulaChecked fs mo f0 = .ok lf)
    {sg : Efc.Sig} {py : Option String} {tnf' : Efc.Enf.TNFormula} {pg : Efc.EF.Program}
    (hcf : Efc.EF.compileFront sg py lf tnf = .ok pg) (hrv : EF.revalidate sg tnf true = .ok tnf')
    {b : Span} {allowTable : Bool} {held : List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some ((b, allowTable, held), m, f, d))
    {φ : UFormula S.voc} (hφ : formula (liftN N) f0 = some φ)
    (harl : ∀ d ∈ lf.lets, S.voc.ι (N.ev d.name) = d.args.length)
    (hn : ∀ e ∈ φ.names, (∀ d ∈ lf.lets, N.ev d.name ≠ e) → (∀ p ∈ Efc.frontLetsAt fs mo f0, N.ev p.1 ≠ e) → e ∈ plainEvents (readback S l prog kinds ws tpv))
    (hLN : ∀ d ∈ lf.lets, N.ev d.name ∉ Cau)
    (hAdm : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ d ∈ lf.lets, ev.e ≠ N.ev d.name)
    (hinl : ∀ p ∈ Efc.frontLetsAt fs mo f0, S.voc.ι (N.ev p.1) = p.2)
    (hfun : ∀ p ∈ Efc.frontFunsAt fs mo f0, S.voc.ιF (N.fn p.1) = p.2)
    (hpi : ∀ p ∈ Efc.frontLetsAt fs mo f0, p.1 ∈ lf.lets.map (·.name) ∨ p.1 ∉ (Efc.EF.letPols tnf).map (·.1))
    (hLNi : ∀ p ∈ Efc.frontLetsAt fs mo f0, N.ev p.1 ∉ Cau)
    (hAdmi : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ p ∈ Efc.frontLetsAt fs mo f0, ev.e ≠ N.ev p.1)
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
    (hXs : ∀ x ∈ tnf'.letNames, x ∈ Xs)
    (hL : Load.load pg = .ok l) {sf : Load.St} (hsf : (Load.loadGo pg).run {} = .ok (l, sf)) (hAg : Agree M sf)
    (hNI : ∀ items perClause known, EF.compileStages sg tnf' = .ok (items, perClause, known) →
      ∃ N0 : List String, (∀ it ∈ items, ∀ x ∈ itemNames it, x ∈ N0) ∧
        (∀ r ∈ perClause.flatten.map (EF.guardObligation known),
          (∀ x ∈ ruleOut r, x ∈ N0) ∧ ∀ x ∈ hostVars r.trigger, x ∈ N0) ∧ NamesInj M N0)
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hrun : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hadm : Adm ρ)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      ∃ (σA σP : Str S.voc.toSignature) (Γ : Set (Obl S.voc)) (P : Str S.voc.toSignature → Prop),
        (∀ items perClause known, EF.compileStages sg tnf' = .ok (items, perClause, known) →
          ∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ pg.items.map EF.Item.defName →
            ∀ i, RowsOut M σA i a0 ∧ RowsIn M σA i a0) ∧ CmpOk M (liftN N) σA ∧ (∀ S', P S' ↔ NegP (S := S) (liftN N) (EF.negLets tnf') S') ∧
        (∀ {s0 : Load.St} {ctx : Enf.Ctx} {m' : Enf.LetMap} {e : Enf.Effect} {hh : Enf.Held} {lfe : LEff S.voc}
          {rd : EF.RuleDef} {cr : Core.Rule},
          LoadProof.Ok s0 → Step s0 sf →
          (∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, LoadProof.DefOf s0 sf it d) ∨ LoadProof.FilterOf s0 sf it) →
          ctx.held = held → EF.Effect.held e = some hh → EffCorr (liftN N) ctx m' e lfe →
          RuleOf s0 sf l.prog.excuses rd cr →
          (∀ items perClause known, EF.compileStages sg tnf' = .ok (items, perClause, known) →
            EffRule M σA known pg tnf' e rd) →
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
        (∀ i (ev : Paper.Event S.voc.toSignature), ev.e ∈ φ.names → (∀ d ∈ lf.lets, N.ev d.name ≠ ev.e) → (∀ p ∈ Efc.frontLetsAt fs mo f0, N.ev p.1 ≠ ev.e) →
          (ev ∈ σA.D i ↔ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i)) ∧
        (∀ e ∈ φ.names, (∀ d ∈ lf.lets, N.ev d.name ≠ e) → (∀ p ∈ Efc.frontLetsAt fs mo f0, N.ev p.1 ≠ e) → ∀ o ∈ Γ, e ≠ o.2.1) ∧
        Γ = {o | o ∈ letObls (S := S) N tnf'.letNames} ∧
        (∀ x ∈ tnf'.letNames, ∀ b : Bool, ¬ Raised tnf' x b →
          NeverAsked σA (if b then cauObl (S := S) N x else supObl N x)) ∧
        (∀ x ∈ EF.negLets tnf', ∀ a, a ≠ EF.san (x ++ "_pos") → M.rel a ≠ M.rel (EF.san (x ++ "_pos"))) ∧
        (∀ x ∈ EF.negLets tnf', ∀ a, a ≠ EF.san (x ++ "_neg") → M.rel a ≠ M.rel (EF.san (x ++ "_neg"))) ∧
        (∀ e ∈ φ.names, ∀ x ∈ EF.negLets tnf', e ≠ N.ev (x ++ "_pos")) ∧
        (∀ d ∈ lf.lets, ∀ B, formula (liftN N) d.body = some B → d.name ∈ EF.negLets tnf' →
          LetMeansFor (withObl σA Γ) .plus (N.ev (d.name ++ "_neg")) (d.args.map ((liftN N).var ·.1)) B) ∧
        (∀ d ∈ lf.lets, ∀ B : UFormula S.voc, formula (liftN N) d.body = some B → EF.letFuture tnf' d.name = true →
          ∀ a, a ≠ EF.san d.name → M.rel a ≠ M.rel (EF.san d.name)) ∧
        (∀ d ∈ lf.lets, ∀ B, formula (liftN N) d.body = some B → EF.letFuture tnf' d.name = true →
          LetMeansFor (withObl σA Γ) .plus (N.ev d.name) (d.args.map ((liftN N).var ·.1)) B) ∧
        ∀ d ∈ lf.lets, ∀ B, formula (liftN N) d.body = some B → EF.letFuture tnf' d.name = false →
          ((d.name, true) ∈ Efc.EF.letPols tnf →
            LetMeansFor (withObl σA Γ) .minus (N.ev d.name) (d.args.map ((liftN N).var ·.1)) B) ∧
          ((d.name, false) ∈ Efc.EF.letPols tnf →
            LetMeansFor (withObl σA Γ) .plus (N.ev d.name) (d.args.map ((liftN N).var ·.1)) B)) :
    SoundEnforcer (readback S l prog kinds ws tpv) Cau Sup Adm φ := by
  obtain ⟨-, -, -, hcc⟩ := compileFront_spec hcf
  obtain ⟨tnf2, hrv2, hcomp, -⟩ := checked_main hcc
  rw [hrv] at hrv2; cases hrv2
  obtain ⟨s0, sf', hok0, hstep, hoksf, h0, hrun', hits, -, -, -, items, -, perClause, -, known, hst, HR⟩ :=
    clause_rule (S := S) hcomp hL
  have hsf' : sf' = sf := by
    rw [hsf] at hrun'; cases hrun'; rfl
  subst hsf'
  obtain ⟨N0, hN1, hN2, hNI0⟩ := hNI items perClause known hst
  refine readback_sound_run S table hok hA hp hk stable hflow O hstab hι hcs hr Adm hvar hfl hev hlf hcf hrv hmr hφ
    harl hn hLN hAdm hinl hfun hpi hLNi hAdmi hAr hF hN hC har har' hextra hdisL hfunL hinj hinj' hXs hok0 hoksf hAg h0
    (Q := fun σA => ∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ pg.items.map EF.Item.defName →
      ∀ i, RowsOut M σA i a0 ∧ RowsIn M σA i a0) (known := known)
    (fun σA hQ cl hcl e he _ _ _ hc => HR hN1 hN2 hNI0 (fun a0 ha hn i => (hQ a0 ha hn i).1)
      (fun a0 ha hn i => (hQ a0 ha hn i).2) cl hcl e he hc)
    hsv ?_
  intro ρ hρ hadm hall
  obtain ⟨σA, σP, Γ, P, hQ, hσ, hP, hexd, rest⟩ := hrun hρ hadm hall
  exact ⟨σA, σP, Γ, P, hQ items perClause known hst, hσ, hP,
    fun hH he hc hro hER => hexd hok0 hstep hits hH he hc hro (fun items' pc' known' hst' => by rw [hst] at hst'; cases hst'; exact hER),
    rest⟩

end main

end EnfflashVerified
