/-
  **`hexd` from `ex_delay`** (`hexd_of`): the excuse of a deferred effect with a held let, where
  it applies at the deadline, gives the effect's `ξ` on `withObl σA Γ`. Parts: the delay and the
  excuse of the loaded rule (`held_rule_when`), the value of `_start` (`held_start_val`).
-/
import Proof.Compiler.ExDelayF
import Proof.Compiler.CoverClause
import Proof.Compiler.HeldFilter

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Paper Efc LoadProof Logic Trace
open EnfflashCore.Ext

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **The effect of a deferred effect with a held let**: its delay `b`, its `ξ` and `EvOk`. -/
theorem held_eff {ctx : Enf.Ctx} {m : Enf.LetMap} {e : Enf.Effect} {hh : Enf.Held}
    (hhe : EF.Effect.held e = some hh) {lf : LEff S.voc} (hcorr : EffCorr N ctx m e lf)
    {labelOf : String → Option String} {trig : EF.EClause} {r : EF.RuleDef}
    (hr : EF.effectRule labelOf trig e = some r) :
    ∃ i b ξ, lf.xi = ξ ∧ EvOk N ctx m i (some hh) b ξ ∧ r.delay = some (b : Int) := by
  unfold EF.effectRule at hr
  cases e with
  | evCau i n ts h | evSup i n ts h =>
    simp only [EF.Effect.held] at hhe; subst hhe
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr
    obtain ⟨b, ξ, rfl, hev⟩ := hcorr
    refine ⟨i, b, ξ, rfl, hev, ?_⟩
    have hdl := hev.1
    cases i with
    | B a b' => simp only [delayOf, Option.some.injEq] at hdl; simp [EF.Interval.right, hdl]
    | U a => simp [delayOf] at hdl
  | _ => simp [EF.Effect.held] at hhe

/-- **The free variables of a held formula** are the variables of the held let's arguments. -/
theorem held_fv (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {i : Efc.Interval} {g : Enf.TF} {hh : Enf.Held} (hokh : Enf.heldOk ctx m ctx.held i g (some hh) = true)
    {φg : UFormula S.voc} (hg : formula N g = some φg) :
    ∀ y ∈ φg.fv, ∃ z ∈ EF.tesVars (hh.args.map EF.termToEf), y = M.var z := by
  obtain ⟨hs, hspec, ha, -⟩ := heldOk_spec hokh
  intro y hy
  obtain ⟨x, hx, rfl⟩ := formula_fvc hid g hg y hy
  have h1 := fvl_terms (S := S) (N := N) hs.args x (heldSpec_vars hspec x hx)
  rw [← terms_beq' hN ha, ← teTs_map hC] at h1
  exact teTs_vars _ _ h1

/-- **The loaded rule of a deferred effect with a held let**: its time is the delay `b` of the
    effect, and the excuse it names is the loaded validation of the held let. -/
theorem held_rule_when {ctx : Enf.Ctx} {m : Enf.LetMap} {e : Enf.Effect} {hh : Enf.Held}
    (hhe : EF.Effect.held e = some hh) {lf : LEff S.voc} (hcorr : EffCorr N ctx m e lf)
    {labelOf : String → Option String} {trig : EF.EClause} {r : EF.RuleDef}
    (hr : EF.effectRule labelOf trig e = some r) {known : List String} {σ : Str S.voc.toSignature}
    {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r) r') {s0 sf : Load.St}
    {exs : List (List Core.Clause)} {cr : Core.Rule} (hof : RuleOf s0 sf exs r' cr)
    {er : engine.Rule V} (hl : liftRule cr = some er) {N' : ℕ} (hw : (whenBack er.when).1 = some N') :
    ∃ i ξ, lf.xi = ξ ∧ EvOk N ctx m i (some hh) N' ξ ∧
      ∃ cs, exs[whenExcuse er.when]? = some cs ∧
        ExcusesIn s0 sf (r'.trigger.patterns.flatMap Load.guardVars) (EF.validateOfHeld hh) cs := by
  obtain ⟨i, b, ξ, hxi, hev, hdel⟩ := held_eff hhe hcorr hr
  have hshape : r' = { EF.guardObligation known r with trigger := r'.trigger } := href.1
  have hd' : r'.delay = some (b : Int) := by
    rw [hshape]; show (EF.guardObligation known r).delay = _
    rw [guardObligation_delay known (held_delay hcorr hhe hr)]; exact hdel
  have hv' := (held_validate (S := S) hhe hr href).2
  obtain ⟨-, -, -, -, x, hwhen, hexc⟩ := hof
  unfold ExcuseIs at hexc
  rw [hv'] at hexc
  obtain ⟨-, cs, hcs, hin, -⟩ := hexc
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨_, _, _, _, w, hw', _, _, rfl⟩ := hl
  cases hc : cr.when with
  | now => rw [hc] at hwhen; obtain ⟨h1, -⟩ := hwhen; rw [hd'] at h1; cases h1
  | delay n y =>
    rw [hc] at hwhen hw'
    obtain ⟨rfl, d, hdd, -, rfl⟩ := hwhen
    rw [hd'] at hdd; cases hdd
    simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hw'
    obtain ⟨n', hn', y', hy', rfl⟩ := hw'
    simp only [whenBack, Option.some.injEq] at hw
    have hN' : N' = b := by rw [← hw, u64_some hn']; simp
    subst hN'
    refine ⟨i, ξ, hxi, hev, cs, ?_, hin⟩
    simp only [whenExcuse, usize_some hy']; exact hcs
  | next n y =>
    rw [hc] at hwhen
    obtain ⟨-, h1, -⟩ := hwhen; rw [hd'] at h1; cases h1

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds) (hm : Efc.Check.meaningOk l = true)
include hok hA hp hk hm

set_option maxHeartbeats 1000000 in
/-- **`hexd` from `ex_delay`.** -/
theorem hexd_of {M : EFNames V} {N : Names Efc.TVar V} (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N)
    {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
    {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    (hτA : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf) (hso : sf.orders = s0.orders)
    (hrel : ∀ n, ordE sf (M.rel n) = sf.orders.find n) (hcmp : ∀ op, ordE sf (M.cmp op) = none)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (harT : ∀ n t p r, r ∈ Ext.tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) t p →
      r.length = S.voc.ι p)
    (htpA : ∀ i ev, ev.e = M.rel "_tp" → (ev ∈ σA.D i ↔ ev ∈ σP.D i))
    (htpP : ∀ i r, r ∈ Mean.rowsAt σP i (M.rel "_tp") →
      r ∈ Mean.rowsAt (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) i (M.rel "_tp"))
    (htp : ∀ k, ∀ r ∈ Mean.rowsAt (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) k (M.rel "_tp"),
      r = [tpv (Trace.plI _ Cau Sup hρ hall k)])
    (hge : ∀ n t a' b', Trace.τI _ Cau Sup hρ hall a' = Trace.τI _ Cau Sup hρ hall b' →
      [tpv (Trace.plI _ Cau Sup hρ hall a'), tpv (Trace.plI _ Cau Sup hρ hall b')] ∈ Ext.tablesAt (readback S l prog kinds ws tpv)
      (TI _ Cau Sup hρ hall n) t (M.cmp .ge) → b' ≤ a')
    {Γ : Set (Obl S.voc)} {Xs : Set String}
    (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    {ctx : Enf.Ctx} {m : Enf.LetMap} {e : Enf.Effect} {hh : Enf.Held} (hhe : EF.Effect.held e = some hh)
    {lf : LEff S.voc} (hcorr : EffCorr N ctx m e lf)
    (hha : ∀ x ∈ EF.tesVars (hh.args.map EF.termToEf), x ≠ "_held")
    {labelOf : String → Option String} {trig : EF.EClause} {r : EF.RuleDef}
    (hr : EF.effectRule labelOf trig e = some r) {known : List String}
    {r' : EF.RuleDef} (href : RuleRef M σA (EF.guardObligation known r) r') {cr : Core.Rule}
    (hof : RuleOf s0 sf l.prog.excuses r' cr) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames r'.trigger))
    (hndh : (ctx.held.map (·.name)).Nodup)
    (hheld : ∀ ld ∈ ctx.held, ld.name = hh.name → ∀ (c : ℤ) (tr : Enf.Trigger), 0 ≤ c →
      ld.switchPos = some (.once (.B (.second 0) (.second c)) tr) →
      sf.orders.find (EF.san hh.name) = none ∧
      ∃ (xs : alloc.vec.Vec U32) (a : eval.Clause V) (rr : Option (eval.Clause V)),
      engine.Def.Table (M.rel (EF.san hh.name)) xs a rr ∈ prog.defs.val ∧
      ∃ (d0 d' : EF.TableDef) (n0 n0' : ℕ),
        (EF.exactTriggerToClause tr).run n0 = .ok (d0.add, n0') ∧ EF.filterWeaker false tr.filter = true ∧
        ItemRef M σA (.table (if hh.marker then EF.markHeld d0 else d0)) (.table d') ∧
        (∃ add₀, LoadedIn s0 sf d'.add [] add₀ ∧ liftClause add₀ = some a) ∧
        (∀ i, SameAt M σA σP i (EF.clauseNames d'.add)) ∧
        (∃ cols, ColsIs sf (d'.columns.map (·.1)) cols ∧ List.Forall₂ (fun k y => u32 k = some y) cols xs.val) ∧
        d0.columns = ld.args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)) ∧
        ∃ wn : ℕ, (winOf ws (M.rel (EF.san hh.name))).2 = (wn : ℕ∞) ∧ (wn : ℤ) = c) :
    ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
      ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
      (∀ n ∈ Efc.Load.firstNums cr.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
      ∀ N', (whenBack er.when).1 = some N' → ∀ j n v, v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v j →
        j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N') →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N')) v →
          lf.xi.sat (withObl σA Γ) v j := by
  intro er k hl hxk Vs hb hfn N' hw j n v hv hs hj hat happ
  obtain ⟨i, ξ, hxi, hev, cs, hcs, hin⟩ := held_rule_when hhe hcorr hr href hof hl hw
  obtain ⟨hdl, i0, I, g, ψ, φg, hi, hI, hbI, hξ, hgp, hg, hψ, hokh⟩ := hev
  rw [hxi, hξ]
  rw [hxk] at happ
  -- the held let of the effect
  obtain ⟨hsp, hspec, -, -, -, ld1, hld1, hn1, -, -, t1, hsw1, -⟩ := heldOk_spec hokh
  obtain ⟨⟨a1, b1, -, hle1, hw1, -⟩, -, -⟩ := heldSpec_sound hN hid hspec ⟨hgp, φg, hg⟩
  rw [hw1] at hsw1
  obtain ⟨hord, xs, a, rr, hd, hbody⟩ := hheld ld1 hld1 hn1 _ t1 (by omega) hsw1
  refine ex_delay S table hok hA hp hk hm hC hN hid hAr hσ (n := n) (j := j) rfl (harT n _) hok0 hoksf hAg hso
    hrel hcmp hR (fun cs' hcs' => by rw [hcs] at hcs'; cases hcs'; exact hin) hord hd
    (fun ld hld hn lo hi tr hsw => by
      have h1 : ld1 = ld := List.inj_on_of_nodup_map hndh hld1 hld (hn1.trans hn.symm)
      subst h1
      rw [hsw1] at hsw
      simp only [Option.some.injEq, Enf.Switch.once.injEq, Efc.Interval.B.injEq] at hsw
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsw
      obtain ⟨d0, d', n0, n0', hex, hwf, rest⟩ := hbody
      obtain ⟨ld0, hld0, hn0, w, t, hsw0, hfs⟩ := heldOk_filter hN hid hokh ⟨hgp, φg, hg⟩
      have : ld0 = ld1 := List.inj_on_of_nodup_map hndh hld0 hld (hn0.trans hn.symm)
      subst this
      rw [hsw1] at hsw0
      simp only [Option.some.injEq, Enf.Switch.once.injEq] at hsw0
      obtain ⟨-, rfl⟩ := hsw0
      obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.1 hfs
      obtain ⟨r1, r2, r3, r4, r5, wn, hwn, hwc⟩ := rest
      exact ⟨d0, d', n0, n0', φ, hex, hwf, hφ, r1, r2, r3, r4, r5, wn, hwn,
        by rw [hwc]; simp only [Efc.Span.minSeconds]; omega⟩) htpA htpP htp
    (hge n _) (E := v) ?_ hi hI hdl hokh ⟨hgp, φg, hg⟩ hg hψ (SX := withObl σA Γ) hτA
    (fun w k h => (hψ _ w k).1 ((held_withObl hC hokh hg hΓ hinj hinj' w k).2 ((hψ _ w k).2 h))) ?_ happ
  · -- `_start` is the time-point's value
    intro hmk
    have hlc : liftClause cr.trigger = some er.trigger := by
      simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨_, _, _, _, _, _, ec, hec, rfl⟩ := hl
      exact hec
    have hR' : Reord M sf.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) := hso ▸ hR
    have hL := loadedIn_Loaded hok0 hoksf hAg hR' hof.1 hlc
    obtain ⟨ev, hev, he, d, hargs, hst⟩ := held_start_tp hhe hmk hcorr hr href hL (hS j) hs
    have h1 : [d] ∈ Mean.rowsAt σP j (M.rel "_tp") := ⟨ev, (htpA j ev he).1 hev, he, hargs⟩
    have h2 := htp j _ (htpP j _ h1)
    simp only [List.cons.injEq, and_true] at h2
    rw [hst, h2]

  · -- the free variables of the held formula are bound by the trigger
    intro y hy
    obtain ⟨z, hz, rfl⟩ := held_fv hN hid hC hokh hg y hy
    have hv' := (held_validate (S := S) hhe hr href).2
    obtain ⟨-, -, -, -, x, -, hexc⟩ := hof
    unfold ExcuseIs at hexc
    rw [hv'] at hexc
    obtain ⟨-, -, -, -, -, -, hnum⟩ := hexc
    rcases hnum z (by rw [feVars_eq]; exact validate_vars hh hz) with hzh | ⟨k', hk', hkn⟩
    · exact absurd hzh (hha z hz)
    · exact hv _ (hfn k' hkn _ (hAg.var z k' hk'))
end

end EnfflashVerified
