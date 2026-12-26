/-
  **A kept let with only a best-effort trigger means its body.** Its item is a filter whose
  clause is the trigger's (`triggerToClause`): where the trigger holds, the clause does
  (`ftrigger_def_means`), so the engine has a row (`kept_ftrigger_switch_plus`); if the trigger is
  exact, a row is a model of the clause, hence of the trigger (`triggerToClause_exact`,
  `kept_ftrigger_switch_minus`). The trigger has the models of the body (`bestChecked_iff`), so
  the let means its body (`best_let_body_means`, via `now_switch_body_plus_of`/`_minus_of`).
-/
import Proof.Compiler.BestLet
import Proof.Compiler.KeptLet
import Proof.Compiler.NowBody

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **A kept filter let made from a trigger means its switch, plus direction.** -/
theorem kept_ftrigger_switch_plus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {x : String} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {body : UFormula S.voc}
    (hb : formula N (((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (t.toFormula true)) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    {d0 d' : EF.LetDef} (hta : EF.triggerToClause t = .ok d0.clause)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList) (hfo : LoadProof.FilterOf s0 sf (.let_ d'))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i)) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .plus (N.ev x) (args.map fun a => N.var a.1) body := by
  have hpar' : d'.params = d0.params := by
    have := congrArg EF.LetDef.params (href.1 d0.clause); simpa using this
  have hname' : d'.name = d0.name := by
    have := congrArg EF.LetDef.name (href.1 d0.clause); simpa using this
  obtain ⟨-, p, args', cbody, hnum, hrel, hin, ks, rfl, hcols⟩ := hfo
  have hq : l.rels[p]? = some (.test (ks.map Efc.Core.Arg.var) cbody) := by
    rw [hrels, Array.getElem?_toList]; exact hrel
  obtain ⟨p', xs, ec, h1, h2, h3, hfb, hrow⟩ :=
    engine_test_row S table hok hA hp hk stable hflow hm hρ hall hAr hq
  have hrow' : ∀ (v : Val S.voc) i, THolds N σA v i t → ∀ r : List S.voc.𝔻, xs.val.map v = r.map some →
      ∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = p' ∧ ev.args = r :=
    fun v i hs r hv => hrow i v r hv
      (ftrigger_def_means hC hσ hta href hok0 hoksf hAg hR hcols hin h3 (liftList_some h2) hfb hS hs)
  rw [hpar', hpar] at hcols
  rw [hname', hname] at hnum
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols (liftList_some h2)
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  subst hp'
  refine let_means_plus S (hrow := ?_) (switch_body_trigger hN hC hΓ hinj hinj' htok hres hb hdisj)
    (fun i ev he h => (hev i ev he).1 h)
  intro v i hT r hv
  rw [← hxs] at hv
  exact hrow' v i hT r hv

/-- **A kept exact filter let made from a trigger means its switch, minus direction.** -/
theorem kept_ftrigger_switch_minus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {x : String} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} (hbinds : EF.switchBinds args t = true) {body : UFormula S.voc}
    (hb : formula N (((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (t.toFormula true)) = some body)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {d0 d' : EF.LetDef} (hta : EF.triggerToClause t = .ok d0.clause)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList) (hfo : LoadProof.FilterOf s0 sf (.let_ d'))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .minus (N.ev x) (args.map fun a => N.var a.1) body := by
  have hpar' : d'.params = d0.params := by
    have := congrArg EF.LetDef.params (href.1 d0.clause); simpa using this
  have hname' : d'.name = d0.name := by
    have := congrArg EF.LetDef.name (href.1 d0.clause); simpa using this
  obtain ⟨φf, hφf⟩ := htok.2.2
  obtain ⟨-, p, args', cbody, hnum, hrel, hin, ks, rfl, hcols⟩ := hfo
  have hq : l.rels[p]? = some (.test (ks.map Efc.Core.Arg.var) cbody) := by
    rw [hrels, Array.getElem?_toList]; exact hrel
  obtain ⟨p', xs, ec, h1, h2, h3, hrow⟩ :=
    engine_test_row_rev S table hok hA hp hk stable hflow hm hρ hall hAr hq
  have hL := loaded_of_in hok0 hoksf hAg hR hin h3
  rw [hpar', hpar] at hcols
  rw [hname', hname] at hnum
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols (liftList_some h2)
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  subst hp'
  rintro i ds ⟨ev, hevD, he, ha⟩
  have hevO : ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i :=
    (hev i ev he).2 ((Logic.withObl_agree (fun o ho => he ▸ hxo o ho)).1 hevD)
  obtain ⟨v, hv, hs⟩ := hrow i ev hevO he
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF hs
  have hE := loaded_ref_eholds href.2 hL hS hc
  have hT : THolds N σA w i t := triggerToClause_exact hC hσ hta hwf hex hφf w i hE
  refine ⟨w, ?_, switch_trigger_body hN hC hΓ hinj hinj' htok hres hbinds hb w i hT⟩
  rw [← hxs, ← ha, ← hv]; exact List.map_congr_left hw


/-- **A let with only a best-effort trigger means its body**, where the trigger `t` is made
    again from the body `fb` (`normalizeTriggerBestChecked`). -/
theorem best_let_body_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {x : String} {t : Efc.Enf.Trigger}
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)}
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    -- the body
    {fb : Enf.TF} {Bd : UFormula S.voc} (hf : formula N fb = some Bd) (hokf : Ok (S := S) N (Enf.stripExists fb))
    {ctx : Enf.Ctx} {mm : Enf.LetMap} {vars : Option (List Efc.TVar)}
    (hn : Enf.normalizeTriggerBestChecked ctx mm vars (Enf.Trigger.make (Enf.stripExists fb)) = some t)
    (hfvb : Bd.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists fb).1.map N.var)
    (dd : S.voc.𝔻)
    {d0 d' : EF.LetDef} (hta : EF.triggerToClause t = .ok d0.clause)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    (sgn : Sign)
    (hsupp : sgn = .minus → EF.switchBinds args t = true ∧ EF.filterWeaker false t.filter = true ∧
      t.guards.all (·.all EF.exactGuard) = true)
    (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList) (hfo : LoadProof.FilterOf s0 sf (.let_ d'))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) Bd := by
  have hok0' : TOk (S := S) N (Enf.Trigger.make (Enf.stripExists fb)) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  have hni := bestChecked_iff hN hok0' hn
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN hni.1 true).1.2
  obtain ⟨bsw, hb, -⟩ := existsFold_sat (S := S) (N := N)
    ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)) _ hβ
  cases sgn with
  | plus =>
    exact now_switch_body_plus_of hN hf hni hb hfvb hdisjb dd
      (kept_ftrigger_switch_plus S table hok hA hp hk stable hflow hm hAr hN hC hσ hni.1 hres hb hdisj hta
        hpar hname href hok0 hoksf hAg hR hrels hfo hS hΓ hinj hinj' hev)
  | minus =>
    obtain ⟨hbinds, hwf, hex⟩ := hsupp rfl
    exact now_switch_body_minus_of hN hf hni hb hdisj hbinds hid dd
      (kept_ftrigger_switch_minus S table hok hA hp hk stable hflow hm hAr hN hC hσ hni.1 hres hbinds hb hwf
        hex hta hpar hname href hok0 hoksf hAg hR hrels hfo hS hΓ hinj hinj' hev hxo)

end EnfflashVerified
