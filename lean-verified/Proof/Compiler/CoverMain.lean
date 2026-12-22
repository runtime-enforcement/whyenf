/-
  `Covered` for the clauses that the main replayed clauses of the compiler cover
  (`covered_main`): each has the rule of its effect, compiled and loaded (`clause_rule`), with
  the trigger read alike on `σA` and `withObl σA Γ` (`triggersReservedOk`), the obligations'
  guard (`oblEffectsOk`), `_start` bound by the time-point (`startFree`), and the excuse `⊥`
  or, for a held let, its own.
-/
import Proof.Final
import Proof.Compiler.CoverClause
import Proof.Compiler.LetTrigger
import Proof.CoveredUnder

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace
open EnfflashCore.Ext

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **The rule `rd` of the program is the one compiled from the effect `e`** of a clause of `tnf`. -/
def EffRule {S : Sem V} (M : EFNames V) (σA : Str S.voc.toSignature) (known : List String) (pg : EF.Program)
    (tnf : Enf.TNFormula) (e : Enf.Effect) (rd : EF.RuleDef) : Prop :=
  ∃ cl ∈ tnf.clauses, e ∈ cl.effects ∧ ∃ trig labelOf r, EF.triggerToClause cl.trigger = .ok trig ∧
    EF.effectRule labelOf trig e = some r ∧ RuleRef M σA (EF.guardObligation known r) rd ∧ rd ∈ pg.rules

theorem validate_none {known : List String} {r rd : EF.RuleDef} {σ : Str S.voc.toSignature}
    (href : RuleRef M σ (EF.guardObligation known r) rd) {labelOf : String → Option String}
    {trig : EF.EClause} {e : Enf.Effect} (hre : EF.effectRule labelOf trig e = some r)
    (hh : EF.Effect.held e = none) : rd.validate = none := by
  rw [href.1, guardObligation_shape known r]
  show r.validate = none
  rw [(effectRule_out hre).2, hh]; rfl

/-- **A suppressing rule's event is no obligation's**: `supEffectsOk`. -/
theorem sup_nob (hC : Compat M N) {tnf : Enf.TNFormula} (hsup : EF.supEffectsOk tnf = true)
    {cl : Enf.Clause} (hcl : cl ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ cl.effects)
    {labelOf : String → Option String} {trig : EF.EClause} {r : EF.RuleDef}
    (hre : EF.effectRule labelOf trig e = some r) {known : List String} {rd : EF.RuleDef}
    {σ : Str S.voc.toSignature} (href : RuleRef M σ (EF.guardObligation known r) rd)
    {Γ : Set (Obl S.voc)} {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x))) :
    (rd.action == .cause) = false → ∀ o ∈ Γ, M.rel rd.event ≠ o.2.1 := by
  intro hact o ho
  have h1 := congrArg EF.RuleDef.event href.1
  have h2 := congrArg EF.RuleDef.event (guardObligation_shape known r)
  have h3 := congrArg EF.RuleDef.action href.1
  have h4 := congrArg EF.RuleDef.action (guardObligation_shape known r)
  simp only at h1 h2 h3 h4
  have hev : rd.event = r.event := h1.trans h2
  have hac : rd.action = r.action := h3.trans h4
  rw [hac] at hact
  simp only [EF.supEffectsOk, List.all_eq_true] at hsup
  have hs := hsup cl hcl e he
  obtain ⟨n, hrn, hn⟩ : ∃ n, r.event = EF.san n ∧ EF.reservedName n = false := by
    cases e <;> simp only [EF.effectRule, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, Option.bind_none, reduceCtorEq] at hre <;> subst hre
    all_goals first
      | (exact ⟨_, rfl, by simpa using hs⟩)
      | (exact absurd hact (by rfl))
      | (cases hact)
      | (revert hact; decide)
      | (simp [BEq.beq] at hact)
  obtain ⟨x, hxX, hx | hx⟩ := hΓ o ho
  · rw [hx, ← hC.rel, hev, hrn]
    exact hinj _ x hxX (reserved_ne (by simpa [EF.reservedName] using hn) x).1
  · rw [hx, ← hC.rel, hev, hrn]
    exact hinj' _ x hxX (reserved_ne (by simpa [EF.reservedName] using hn) x).2

/-- **`Covered`'s condition for one clause of the formula**, under a guard `Θ`. -/
theorem covered_one (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)}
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
    {c : LClause S.voc} {cl : Enf.Clause} (hcl' : cl ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ cl.effects)
    (hec : EffCorr N ctx m e c.eff) {τ : UFormula S.voc} (hτ : formula N (EF.triggerFormula cl.trigger) = some τ)
    (Θ : ℕ → Paper.Val S.voc → Prop)
    (htσ : ∀ w i, w.Covers c.vars → Θ i w → c.trig.sat (withObl σA Γ) w i → τ.sat σA w i) :
    ∃ (ℓ : Option Paper.Label) (α : Paper.Sign) (p : S.voc.ℰ) (ts : List (Paper.Term S.voc))
      (dl nx : Option ℕ) (cl' : Paper.Clause S.voc) (V' : Set S.voc.𝕍) (ξ : UFormula S.voc),
      Paper.Item.rule ℓ α p ts dl nx cl' ∈ (readback S l prog kinds ws tpv).prog.items ∧
      (∃ sec ∈ (readback S l prog kinds ws tpv).prog.sections, Paper.Item.rule ℓ α p ts dl nx cl' ∈ sec.2) ∧
      p ∈ plainEvents (readback S l prog kinds ws tpv) ∧
      RuleOk (readback S l prog kinds ws tpv) Cau Sup hρ hall (.rule ℓ α p ts dl nx cl') α p ts dl nx cl' V' ξ
        (withObl σA Γ) ∧
      (∀ m w, Signed α p ts (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) w m →
        Signed α p ts (withObl σA Γ) w m) ∧
      ∀ w i, w.Covers c.vars → Θ i w →
        c.trig.sat (withObl σA Γ) w i →
        c.eff.Holds (withObl σA Γ) (dlI _ Cau Sup hρ hall) w i ∨ ∃ w' : Paper.Val S.voc,
          ((ruleClause α p ts dl nx cl' ξ).eff.Holds (withObl σA Γ) (dlI _ Cau Sup hρ hall) w' i →
            c.eff.Holds (withObl σA Γ) (dlI _ Cau Sup hρ hall) w i) ∧
          w'.Covers V' ∧ (Mean.clauseF cl').sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) w' i := by
  obtain ⟨trig, labelOf, r, rd, ht, hre, href, hrd, sec, hsec, cr, hcr, hof, hnow⟩ :=
    hrule cl hcl' e he hec
  have hobl := hobl_main hC hobk hcl' he hec hre (σ := σA) hΓl har known (dlI _ Cau Sup hρ hall)
  have hsig : ∀ {er : engine.Rule V}, liftRule cr = some er → ∀ n w,
      Signed (signOf er.cause) er.event (Terms.abs S er.args) (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) w n →
      Signed (signOf er.cause) er.event (Terms.abs S er.args) (withObl σA Γ) w n :=
    fun hl n w hs => rule_signed hof hA
      (hev rd.event (by rw [hof.2.1.1]; rfl) hof.2.1.2)
      (sup_nob S hC hsup hcl' he hre href hΓ hinj hinj') hl _ n w hs
  have hstart := hstart_of htpIn ((EF.Effect.held e).any (·.marker))
  cases hh : EF.Effect.held e with
  | none =>
    exact covered_clause S table hok hr hF hp hk hAr hC hid hσ hec hτ _ htσ ht hre known href hok0 hoksf
      hA hR hsec hcr hof (hS rd hrd) (fun i hm => hstart i hm) hsv (startFree_trig hsfr hcl')
      (startFree_params hsfr hcl' he hre) hobl hsig (.neg .top)
      (fun _ _ _ _ h => absurd h (by simp [UFormula.sat]))
      (xi_none S hp h0 hof (validate_none S href hre hh) _)
  | some hh' =>
    exact covered_clause S table hok hr hF hp hk hAr hC hid hσ hec hτ _ htσ ht hre known href hok0 hoksf
      hA hR hsec hcr hof (hS rd hrd) (fun i hm => hstart i hm) hsv (startFree_trig hsfr hcl')
      (startFree_params hsfr hcl' he hre) hobl hsig c.eff.xi
      (held_xi_keep hN hid hC hh hec hre href hof hA hoksf
        (fun x hx => (heldArgs_mem hha hcl' he hh x hx).2) _)
      (xi_held S hN hid hC hh hec (fun x hx => (heldArgs_mem hha hcl' he hh x hx).1) hre href hof hnow hA _
        (hexd hh hec hof ⟨cl, hcl', he, trig, labelOf, r, ht, hre, href, hrd⟩))

/-- **`Covered` for the clauses the main clauses cover.** -/
theorem covered_main (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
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
    {C : Set (LClause S.voc)} (hcov : Covers P N ctx m C (tnf.clauses.take tnf.mainCount)) :
    Covered S (readback S l prog kinds ws tpv) Cau Sup hρ hall (withObl σA Γ) C := by
  intro c hc
  obtain ⟨cl, hcl, e, he, hcorr⟩ := hcov c hc
  have hcl' : cl ∈ tnf.clauses := List.mem_of_mem_take hcl
  obtain ⟨-, hec, -, τ, hτ, -, hmon⟩ := hcorr
  obtain ⟨ℓ, α, p, ts, dl, nx, cl', V', ξ, h1, h2, h3, h4, h5, h6⟩ :=
    covered_one S table hok hr hF hp hk hAr hN hC hid hσ hobk hsfr hha hsup hΓ hΓl har hinj hinj' hok0 hoksf hA
      hR h0 hrule hS htpIn hsv hev hexd hcl' he hec hτ (fun _ _ => True)
      (fun w i _ _ h => (main_trigger_withObl hC hτ (triggersReserved_mem hchk hcl) hΓ hinj hinj' w i).1
        (hmon _ hP w i h))
  exact ⟨ℓ, α, p, ts, dl, nx, cl', V', ξ, h1, h2, h3, h4, h5, fun w i hw ht => h6 w i hw trivial ht⟩


/-- **`Covered`, under the let's request, for the clauses that a let's replayed clauses cover**:
    those of the program are them with the request first in each conjunction of guards. -/
theorem covered_let (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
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
    (hshape : ∀ cl0 ∈ cs0, { cl0 with
      trigger := (addG (Enf.mkF (.pred n (args.map fun a => Enf.dummyVar a.1))) cl0.trigger) } ∈
        tnf.clauses.drop tnf.mainCount)
    {C : Set (LClause S.voc)} (hcov : Covers P N ctx m C cs0) :
    CoveredUnder S (readback S l prog kinds ws tpv) Cau Sup hρ hall (withObl σA Γ) C
      (fun i w => Asked σA (N.ev n) (args.map fun a => N.var a.1) i w) := by
  intro c hc
  obtain ⟨cl0, hcl0, e, he, hcorr⟩ := hcov c hc
  have hmem := hshape cl0 hcl0
  obtain ⟨-, hec, -, τ0, hτ0, -, hmon⟩ := hcorr
  obtain ⟨τ, hτ, himp⟩ := guarded_trigger (request_formula (S := S) (N := N) n args) hτ0
  exact covered_one S table hok hr hF hp hk hAr hN hC hid hσ hobk hsfr hha hsup hΓ hΓl har hinj hinj' hok0 hoksf hA
    hR h0 hrule hS htpIn hsv hev hexd (List.mem_of_mem_drop hmem) he hec hτ _
    (fun w i _ hΘ h => himp σA w i (asked_pred hΘ)
      ((main_trigger_withObl hC hτ0 (let_body_reserved hlr hmem rfl) hΓ hinj hinj' w i).1 (hmon _ hP w i h)))


/-- **A let's obligation is enforced by its clauses** (`LetObl`), on `withObl σA Γ` with the base
    structure `σA`: its replayed clauses `cs0` cover an alternative `C` that `Rw` derives for its
    body, and they are in the program with the request first. Its meaning (`LetMeans`) and the
    well-formedness of its parameters are given. -/
theorem let_obl (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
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
    {ob : Obl S.voc} (hob : ob ∈ Γ) {n : String} (hn : ob.2.1 = N.ev n)
    {args : List (Efc.TVar × Option Efc.Ty)} (hnd : (args.map fun a => N.var a.1).Nodup)
    (hlen : S.voc.ι ob.2.1 = (args.map fun a => N.var a.1).length)
    {body : UFormula S.voc} (hfv : body.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hcl : Clean body {x | x ∈ args.map fun a => N.var a.1})
    (hmean : LetMeansFor (withObl σA Γ) ob.2.2 ob.1 (args.map fun a => N.var a.1) body)
    {Γ₀ : Set (Obl S.voc)} {𝒞 : Logic.CSet S.voc} (hrw : Rw Γ₀ P (Mode.ofSign ob.2.2) body 𝒞)
    {C : Set (LClause S.voc)} (hC𝒞 : C ∈ 𝒞) {cs0 : List Enf.Clause}
    (hshape : ∀ cl0 ∈ cs0, { cl0 with
      trigger := (addG (Enf.mkF (.pred n (args.map fun a => Enf.dummyVar a.1))) cl0.trigger) } ∈
        tnf.clauses.drop tnf.mainCount)
    (hcov : Covers P N ctx m C cs0) :
    LetObl (withObl σA Γ) σA (dlI _ Cau Sup hρ hall) Γ₀ P ob := by
  have hcu := covered_let S table hok hr hF hp hk hAr hN hC hid hσ hP hlr hobk hsfr hha hsup hΓ hΓl har hinj hinj'
    hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hexd hshape hcov
  have hsat := satrel_under S table hok hAg hp hk hr hρ hall hAr (S' := withObl σA Γ) hτ hcu
  refine ⟨withObl_askedIn hob hdis hfun, .inr ⟨_, body, 𝒞, C, hnd, hlen, hfv, hcl, hmean, hrw, hC𝒞,
    fun i c hc w hw hΘ ht => hsat i c hc w hw (by rw [← hn]; exact hΘ.1) ht⟩⟩

end EnfflashVerified
