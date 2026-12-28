/-
  `Covered`'s condition for one clause of the logic (`covered_clause`): the rule of the engine
  that its effect becomes is a rule of a section of the program read back, on a plain event,
  with `RuleOk` for the excuse `ξ'`, and its clause is implied by the clause's trigger.
-/
import Proof.Compiler.CoverOne
import Proof.Compiler.RuleOkNone

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace
open EnfflashCore.Ext

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ)}

theorem mem_rules {sec₀ : Efc.Core.Section} (hs : sec₀ ∈ l.prog.sections) {cr : Efc.Core.Rule}
    (hr : cr ∈ sec₀.rules) : cr ∈ Efc.Check.rules l.prog :=
  List.mem_flatMap.2 ⟨sec₀, hs, hr⟩

/-- **`Covered`'s condition for one clause**, with the structure of the run as `σC`. -/
theorem covered_clause (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hC : Compat M N) (hid : IdentVar N) {σ S' σP : Draft.Str S.voc} (hσ : CmpOk M N σ)
    {ctx : Enf.Ctx} {m : Enf.LetMap}
    {c : LClause S.voc} {cl : Enf.Clause} {e : Enf.Effect} (hec : EffCorr N ctx m e c.eff)
    {τ : UFormula S.voc} (hτ : formula N (EF.triggerFormula cl.trigger) = some τ)
    (Θ : ℕ → (S.voc.𝕍 → S.voc.𝔻) → Prop)
    (htσ : ∀ w i, Θ i w → c.trig.sat S' w i → τ.sat σ w i)
    {trig : EF.EClause} (ht : EF.triggerToClause cl.trigger = .ok trig)
    {labelOf : String → Option String} {r : EF.RuleDef} (hre : EF.effectRule labelOf trig e = some r)
    (known : List String) {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r) r')
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hA : Agree M sf)
    (hR : Reord M sf.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {sec₀ : Efc.Core.Section} (hs : sec₀ ∈ l.prog.sections) {cr : Core.Rule} (hcr : cr ∈ sec₀.rules)
    (hof : RuleOf s0 sf l.prog.excuses r' cr)
    (hS : ∀ i, SameAt M σ σP i (EF.clauseNames r'.trigger))
    (hstart : ∀ i, (EF.Effect.held e).any (·.marker) = true →
      ∃ d, ∀ w : (S.voc.𝕍 → S.voc.𝔻), w (M.var "_start") = d → GPHolds M σ w i (EF.outTp "_start"))
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hsf : ∀ x ∈ Efc.fv (EF.triggerFormula cl.trigger), EF.san x.1 ≠ "_start")
    (hpar : ∀ x ∈ EF.tesVars r.params, x ≠ "_start")
    (hobl : ∀ w i, (r.action == .cause && EF.isPrefix r.event "Cau_") = true →
      (r.delay.isSome || r.tpOffset.isSome) = false → known.contains (EF.dropPrefix r.event 4) = true →
      ¬ (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i →
        c.eff.Holds S' (dlI _ Cau Sup hρ hall) w i)
    (hsig : ∀ {er : engine.Rule V}, liftRule cr = some er → ∀ m w,
      Signed (signOf er.cause) er.event (Terms.abs S er.args) (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) w m →
      Signed (signOf er.cause) er.event (Terms.abs S er.args) S' w m)
    (ξ' : UFormula S.voc)
    (hξ : ∀ (w w' : (S.voc.𝕍 → S.voc.𝔻)) i, (∀ x ∈ ruleOut (EF.guardObligation known r), x ≠ "_start" →
        (M.var x).val < sf.fresh → w' (M.var x) = w (M.var x)) → ξ'.sat S' w' i → c.eff.xi.sat S' w i)
    (hx : ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
      ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
      (∀ n ∈ Efc.Load.firstNums cr.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
      (∀ (v w : S.voc.𝕍 → S.voc.𝔻) j, (∀ y ∈ Vs, v y = w y) → ξ'.sat S' v j → ξ'.sat S' w j) ∧
      (∀ N, (whenBack er.when).1 = none → (whenBack er.when).2 = some N → ∀ j (v : Draft.Val S.voc), v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall (j + N))
            (τI _ Cau Sup hρ hall (j + N))) v → ξ'.sat S' v.tot j) ∧
      (∀ N, (whenBack er.when).1 = some N → ∀ j n (v : Draft.Val S.voc), v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
        j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N) →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N)) v →
          ξ'.sat S' v.tot j)) :
    ∃ (ℓ : Option Draft.Label) (α : Draft.Sign) (p : S.voc.ℰ) (ts : List (Draft.Term S.voc.toNames))
      (dl nx : Option ℕ) (cl' : Draft.Clause S.voc.toNames) (vf : Draft.Filter S.voc.toNames) (V' : Set S.voc.𝕍)
        (ξ : UFormula S.voc),
      Draft.Item.rule ℓ α p ts dl nx cl' vf ∈ (readback S l prog kinds ws tpv).prog.items ∧
      (∃ sec ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), Draft.Item.rule ℓ α p ts dl nx cl' vf ∈ sec.2) ∧
      p ∈ plainEvents (readback S l prog kinds ws tpv) ∧
      RuleOk (readback S l prog kinds ws tpv) Cau Sup hρ hall (.rule ℓ α p ts dl nx cl' vf) α p ts dl nx cl' V' ξ S' ∧
      (∀ m w, Signed α p ts (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) w m → Signed α p ts S' w m) ∧
      ∀ w i, Θ i w → c.trig.sat S' w i →
        c.eff.Holds S' (dlI _ Cau Sup hρ hall) w i ∨ ∃ w' : (S.voc.𝕍 → S.voc.𝔻),
          ((ruleClause α p ts dl nx cl' ξ).eff.Holds S' (dlI _ Cau Sup hρ hall) w' i →
            c.eff.Holds S' (dlI _ Cau Sup hρ hall) w i) ∧
          (Mean.clauseF cl').sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) w' i := by
  obtain ⟨k, er, hl, hitem, hsec, hxk⟩ := rule_in_readback S (kinds := kinds) (ws := ws) (tpv := tpv) hp hs hcr
  have hr₀ := mem_rules hs hcr
  obtain ⟨Vs, hb, hrok⟩ := ruleok_of S table hok hr hp hk hr₀ hl k ξ' S'
    (fun Vs hb hn => hx k hl hxk Vs hb hn)
  refine ⟨_, _, _, _, _, _, _, _, Vs, ξ', hitem, hsec, (rule_plain S table hr hp hk hr₀ hl), hrok, hsig hl, ?_⟩
  exact covered_trig hC hid hσ hec hτ Θ htσ ht hre known href hok0 hoksf hA hR hof hl hS _
    hstart hsv hsf hpar hobl ξ' hξ

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace
open EnfflashCore.Ext

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ)}

/-- The excuse of a clause without a held let: `⊥`. -/
theorem xi_none (hp : liftProgram l.prog = some prog) (h0 : l.prog.excuses[0]? = some [])
    {s0 sf : Load.St} {rd : EF.RuleDef} {cr : Core.Rule} (hof : RuleOf s0 sf l.prog.excuses rd cr)
    (hv : rd.validate = none) (S' : Draft.Str S.voc) :
    ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
      ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
      (∀ n ∈ Efc.Load.firstNums cr.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
      (∀ (v w : S.voc.𝕍 → S.voc.𝔻) j, (∀ y ∈ Vs, v y = w y) → (Draft.Formula.neg .top).sat S' v j →
        (Draft.Formula.neg .top).sat S' w j) ∧
      (∀ N, (whenBack er.when).1 = none → (whenBack er.when).2 = some N → ∀ j (v : Draft.Val S.voc), v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall (j + N))
            (τI _ Cau Sup hρ hall (j + N))) v → (Draft.Formula.neg .top).sat S' v.tot j) ∧
      (∀ N, (whenBack er.when).1 = some N → ∀ j n (v : Draft.Val S.voc), v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
        j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N) →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N)) v →
          (Draft.Formula.neg .top).sat S' v.tot j) :=
  fun k hl hxk Vs _ _ => excuse_none S hp h0 hof hv hl hxk S' Vs

/-- The excuse of a clause with a held let: the clause's own, `◇_I ψ`; its `exDelay` given. -/
theorem xi_held (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {e : Enf.Effect} {hh : Enf.Held} (hhe : EF.Effect.held e = some hh) {lf : LEff S.voc}
    (hcorr : EffCorr N ctx m e lf) (hha : ∀ x ∈ EF.tesVars (hh.args.map EF.termToEf), x ≠ "_held")
    {trig : EF.EClause} {labelOf : String → Option String} {r : EF.RuleDef}
    (hr : EF.effectRule labelOf trig e = some r) {known : List String} {σ : Draft.Str S.voc}
    {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r) r') {s0 sf : Load.St}
    {cr : Core.Rule} (hof : RuleOf s0 sf l.prog.excuses r' cr) (hnow : cr.when = .now → r'.validate = none)
    (hA : Agree M sf) (S' : Draft.Str S.voc)
    (hexd : ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
      ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
      (∀ n ∈ Efc.Load.firstNums cr.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
      ∀ N, (whenBack er.when).1 = some N → ∀ j n (v : Draft.Val S.voc), v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
        j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N) →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N)) v →
          lf.xi.sat S' v.tot j) :
    ∀ {er : engine.Rule V} (k : ℕ), liftRule cr = some er →
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when →
      ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
      (∀ n ∈ Efc.Load.firstNums cr.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
      (∀ (v w : S.voc.𝕍 → S.voc.𝔻) j, (∀ y ∈ Vs, v y = w y) → lf.xi.sat S' v j → lf.xi.sat S' w j) ∧
      (∀ N, (whenBack er.when).1 = none → (whenBack er.when).2 = some N → ∀ j (v : Draft.Val S.voc), v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall (j + N))
            (τI _ Cau Sup hρ hall (j + N))) v → lf.xi.sat S' v.tot j) ∧
      (∀ N, (whenBack er.when).1 = some N → ∀ j n (v : Draft.Val S.voc), v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
        j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N) →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N)) v →
          lf.xi.sat S' v.tot j) := by
  intro er k hl hxk Vs hb hn
  refine ⟨held_xi_exfv hN hid hC hhe hcorr hha hr href hof hA hn S', fun N _ h2 => ?_, hexd k hl hxk Vs hb hn⟩
  rw [(held_when hhe hr href hof hnow hl).1] at h2; cases h2

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic EnfflashCore

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **The held formula of a deferred effect reads `withObl σ Γ` as `σ`** (`hSX` of `ex_delay`):
    `heldOk` checks that its names are no obligation's. -/
theorem held_withObl (hC : Compat M N) {ctx : Enf.Ctx} {m : Enf.LetMap} {i : Efc.Interval} {g : Enf.TF}
    {hh : Enf.Held} (hok : Enf.heldOk ctx m ctx.held i g (some hh) = true) {φg : UFormula S.voc}
    (hg : formula N g = some φg) {σ : Draft.Str S.voc} {Γ : Set (Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (w : (S.voc.𝕍 → S.voc.𝔻)) (j : ℕ) : φg.sat (withObl σ Γ) w j ↔ φg.sat σ w j := by
  obtain ⟨-, -, -, -, hres, -⟩ := heldOk_spec hok
  exact main_trigger_withObl hC hg (fun n hn => by simpa [EF.reservedName] using hres n hn) hΓ hinj hinj' w j

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic EnfflashCore LoadProof

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

theorem guardObligation_delay (known : List String) {r : EF.RuleDef} (h : r.delay.isSome = true) :
    EF.guardObligation known r = r := by
  unfold EF.guardObligation
  split_ifs with h1 h2 <;> first | rfl | simp_all

theorem addGuard_gp {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} {g : EF.GP} {c : EF.EClause}
    (h : EHolds M σ v i (EF.addGuard g c)) : GPHolds M σ v i g := by
  obtain ⟨hp, -⟩ := h
  unfold EF.addGuard at hp
  cases hc : c.patterns with
  | nil =>
    simp only [hc] at hp
    rcases hp with hp | ⟨k, hk, hall⟩
    · cases hp
    · rw [List.mem_singleton] at hk; subst hk; exact hall g (List.mem_singleton_self g)
  | cons k ks =>
    simp only [hc] at hp
    rcases hp with hp | ⟨k', hk', hall⟩
    · cases hp
    · obtain ⟨k'', -, rfl⟩ := List.mem_map.1 hk'
      exact hall g (List.mem_append_right _ (List.mem_singleton_self g))

/-- **Where the loaded rule of a marked held effect holds, `_start` is a `_tp` event's value.** -/
theorem held_start_tp {e : Enf.Effect} {hh : Enf.Held} (hhe : EF.Effect.held e = some hh) (hm : hh.marker = true)
    {ctx : Enf.Ctx} {m : Enf.LetMap} {lf : LEff S.voc} (hcorr : EffCorr N ctx m e lf)
    {labelOf : String → Option String} {trig : EF.EClause} {r : EF.RuleDef}
    (hr : EF.effectRule labelOf trig e = some r) {known : List String} {σA σP σC : Draft.Str S.voc}
    {r' : EF.RuleDef} (href : RuleRef M σA (EF.guardObligation known r) r')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC r'.trigger ec fr)
    {j : ℕ} (hS : SameAt M σA σP j (EF.clauseNames r'.trigger)) {v : (S.voc.𝕍 → S.voc.𝔻)}
    (hs : (Mean.clauseF (clauseBack S ec)).sat σC v j) :
    ∃ ev ∈ σA.D j, ev.1 = M.rel "_tp" ∧ ∃ d, ev.2 = [d] ∧ v (M.var "_start") = d := by
  have h1 := loaded_eholds hL hs
  have h2 := (eholds_congr hS v).2 h1
  have h3 := href.2.2 v j h2
  rw [guardObligation_delay known (held_delay hcorr hhe hr), (effectRule_out hr).1] at h3
  simp only [hhe, Option.any_some, hm, if_true] at h3
  obtain ⟨ev, hev, he, hargs⟩ := addGuard_gp h3
  refine ⟨ev, hev, he, ?_⟩
  revert hargs
  generalize ev.2 = xs
  intro hargs
  cases hargs with
  | cons h0 hnil => cases hnil; exact ⟨_, rfl, h0⟩

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic EnfflashCore LoadProof

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V}

/-- `hstart` of `clause_trigger` from a `_tp` event at every time-point of `σ`. -/
theorem hstart_of {σ : Draft.Str S.voc} {tpw : ℕ → V}
    (htpIn : ∀ i, ∃ ev ∈ σ.D i, ev.1 = M.rel "_tp" ∧ ev.2 = [tpw i]) (b : Bool) :
    ∀ i, b = true → ∃ d, ∀ w : (S.voc.𝕍 → S.voc.𝔻), w (M.var "_start") = d → GPHolds M σ w i (EF.outTp "_start") := by
  intro i _
  obtain ⟨ev, hev, he, hargs⟩ := htpIn i
  refine ⟨tpw i, fun w hw => ⟨ev, hev, he, ?_⟩⟩
  rw [hargs]
  exact List.Forall₂.cons hw List.Forall₂.nil

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic EnfflashCore LoadProof

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V}

theorem rule_event {s0 sf : Load.St} {exs : List (List Core.Clause)} {rd : EF.RuleDef} {cr : Core.Rule}
    (hof : RuleOf s0 sf exs rd cr) (hA : Agree M sf) {er : enfflash_core.engine.Rule V}
    (hl : liftRule cr = some er) : er.event = M.rel rd.event := by
  obtain ⟨-, ⟨hn, -⟩, -⟩ := hof
  have h1 := hA.rel _ _ hn
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨p, hp, _, _, _, _, _, _, rfl⟩ := hl
  rw [hp] at h1; exact Option.some.inj h1

theorem signed_events {σ σ' : Draft.Str S.voc} {e : S.voc.ℰ} {m : ℕ}
    (h : ∀ ev : Draft.REv S.voc, ev.1 = e → (ev ∈ σ.D m ↔ ev ∈ σ'.D m)) {α : Sign}
    {ts : List (Term S.voc.toNames)} {w : (S.voc.𝕍 → S.voc.𝔻)} : Signed α e ts σ w m ↔ Signed α e ts σ' w m := by
  have hp : (Draft.Formula.pred e ts).sat σ w m ↔ (Draft.Formula.pred e ts).sat σ' w m := by
    simp only [Draft.Formula.sat]
    exact h _ rfl
  cases α
  · exact hp
  · exact not_congr hp

/-- **What the rule of a compiled rule does on the run, it does on `withObl σA Γ`**, if `σA` has
    the run's events of its name and no obligation has that name. -/
theorem rule_signed {s0 sf : Load.St} {exs : List (List Core.Clause)} {rd : EF.RuleDef} {cr : Core.Rule}
    (hof : RuleOf s0 sf exs rd cr) (hA : Agree M sf) {σO σA : Draft.Str S.voc} {Γ : Set (Obl S.voc)}
    (hev : ∀ m (ev : Draft.REv S.voc), ev.1 = M.rel rd.event → (ev ∈ σO.D m ↔ ev ∈ σA.D m))
    (hnob : (rd.action == .cause) = false → ∀ o ∈ Γ, M.rel rd.event ≠ o.2.1)
    {er : enfflash_core.engine.Rule V} (hl : liftRule cr = some er)
    (ts : List (Term S.voc.toNames)) (m : ℕ) (w : (S.voc.𝕍 → S.voc.𝔻))
    (hs : Signed (signOf er.cause) er.event ts σO w m) :
    Signed (signOf er.cause) er.event ts (withObl σA Γ) w m := by
  have hc : er.cause = cr.cause := by
    simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hl
    rfl
  have hmin : signOf er.cause = .minus → (rd.action == .cause) = false := by
    intro hm
    rw [← hof.2.2.1, ← hc]
    cases h : er.cause
    · rfl
    · simp [signOf, h] at hm
  rw [rule_event hof hA hl] at hs ⊢
  exact withObl_signed (fun hm => hnob (hmin hm)) ((signed_events (hev m)).1 hs)

end EnfflashVerified

namespace EnfflashVerified
open Efc

theorem startFree_trig {tnf : Enf.TNFormula} (h : EF.startFree tnf = true) {cl : Enf.Clause}
    (hcl : cl ∈ tnf.clauses) : ∀ x ∈ Efc.fv (EF.triggerFormula cl.trigger), EF.san x.1 ≠ "_start" := by
  intro x hx
  simp only [EF.startFree, List.all_eq_true, Bool.and_eq_true] at h
  simpa using (h cl hcl).1 x hx

theorem startFree_params {tnf : Enf.TNFormula} (h : EF.startFree tnf = true) {cl : Enf.Clause}
    (hcl : cl ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ cl.effects) {labelOf : String → Option String}
    {trig : EF.EClause} {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r) :
    ∀ x ∈ EF.tesVars r.params, x ≠ "_start" := by
  intro x hx
  simp only [EF.startFree, List.all_eq_true, Bool.and_eq_true] at h
  have h2 := (h cl hcl).2 e he x
  have hp : r.params = (EF.effectTerms e).map EF.termToEf := by
    cases e <;> simp [EF.effectRule] at hr <;> (try subst hr) <;> simp [EF.effectTerms]
  rw [hp] at hx
  simpa using h2 hx

theorem heldArgs_mem {tnf : Enf.TNFormula} (h : EF.heldArgsOk tnf = true) {cl : Enf.Clause}
    (hcl : cl ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ cl.effects) {hh : Enf.Held}
    (hhe : EF.Effect.held e = some hh) :
    ∀ x ∈ EF.tesVars (hh.args.map EF.termToEf), x ≠ "_held" ∧ x ≠ "_start" := by
  intro x hx
  simp only [EF.heldArgsOk, List.all_eq_true] at h
  have h2 := h cl hcl e he
  rw [hhe] at h2
  simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
  exact h2 x hx

end EnfflashVerified
