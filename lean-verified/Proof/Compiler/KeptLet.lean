/-
  A plain let kept in the program has a row on the output trace wherever its trigger holds
  (`kept_let_row`): its definition holds there (`let_def_means`), and the engine's rows are
  the models of its definition (`engine_let_row`).
-/
import Proof.Compiler.Assembly
import Proof.EngineLet
import Proof.Compiler.PastOnly
import Proof.Logic.WithObl
import Proof.Compiler.OblGuard
import Proof.Compiler.SnowRev
import Proof.Compiler.SnowExact
import Proof.Compiler.Refined
import Proof.Compiler.Guard

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

theorem kept_let_row (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {n n' : ℕ} {d0 : EF.LetDef} (hsn : (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n'))
    (hB : n' ≤ B) {args : List (Efc.TVar × Option Efc.Ty)}
    (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)))
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {body : Efc.Core.Clause} (hd : Efc.Core.Def.let_ p cols body ∈ l.prog.defs)
    (hdef : DefOf s0 sf (.let_ d') (.let_ p cols body))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) :
    ∃ p' xs, u32 p = some p' ∧ liftList u32 cols = some xs ∧
      ∀ (v : Val S.voc) i, THolds N σA v i t → ∀ r : List S.voc.𝔻, xs.val.map v = r.map some →
        ∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = p' ∧ ev.args = r := by
  obtain ⟨p', xs, ec, h1, h2, h3, hb, hrow⟩ :=
    engine_let_row S table hok hA hp hk stable hflow hm hρ hall hAr hd
  obtain ⟨-, -, hcols, hin⟩ := hdef
  refine ⟨p', xs, h1, h2, fun v i hs r hv => hrow i v r hv ?_⟩
  exact let_def_means hC hσ hF hsn hB hpa hpar href hok0 hoksf hAg hR hcols hin h3 (liftList_some h2) hb hS hs

/-- **A row of a kept exact plain let on the output trace is a model of its trigger** on `σA`
    (`engine_let_row_rev`, `loaded_ref_eholds`, `snowTriggerToClause_exact`). -/
theorem kept_let_row_rev (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {n n' : ℕ} {d0 : EF.LetDef} (hsn : (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n'))
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φ : UFormula S.voc} (hφ : formula N t.filter = some φ)
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {body : Efc.Core.Clause} (hd : Efc.Core.Def.let_ p cols body ∈ l.prog.defs)
    (hdef : DefOf s0 sf (.let_ d') (.let_ p cols body))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) :
    ∃ p' xs, u32 p = some p' ∧ liftList u32 cols = some xs ∧
      ∀ i (ev : Paper.Event S.voc.toSignature), ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i →
        ev.e = p' → ∃ w : Val S.voc, xs.val.map w = ev.args.map some ∧ THolds N σA w i t := by
  obtain ⟨p', xs, ec, h1, h2, h3, hrow⟩ :=
    engine_let_row_rev S table hok hA hp hk stable hflow hm hρ hall hAr hd
  obtain ⟨-, -, -, hin⟩ := hdef
  have hL := loaded_of_in hok0 hoksf hAg hR hin h3
  refine ⟨p', xs, h1, h2, fun i ev hev he => ?_⟩
  obtain ⟨v, hv, hs⟩ := hrow i ev hev he
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF hs
  have hE := loaded_ref_eholds href.2 hL hS hc
  refine ⟨w, ?_, snowTriggerToClause_exact hC hσ hsn hwf hex hφ w i hE⟩
  rw [← hv]; exact List.map_congr_left hw

/-- **A forced filter let kept in the program has a row on the output trace wherever its trigger
    holds** (`filter_def_means`, `engine_test_row`). -/
theorem kept_filter_row (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} (hw : EF.filterWeaker true (EF.triggerFormula t) = true)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {d0 d' : EF.LetDef} (hc0 : d0.clause = { patterns := [], filter := EF.filterOf (EF.triggerFormula t) })
    (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList) (hfo : LoadProof.FilterOf s0 sf (.let_ d'))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) :
    ∃ (p : ℕ) (p' : U32) (ks : List ℕ) (xs : alloc.vec.Vec U32), sf.numbers.find d'.name = some p ∧ u32 p = some p' ∧
      ColsIs sf (d'.params.map (·.1)) ks ∧ liftList u32 ks = some xs ∧
      ∀ (v : Val S.voc) i, THolds N σA v i t → ∀ r : List S.voc.𝔻, xs.val.map v = r.map some →
        ∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = p' ∧ ev.args = r := by
  obtain ⟨-, p, args, body, hnum, hrel, hin, ks, rfl, hcols⟩ := hfo
  have hq : l.rels[p]? = some (.test (ks.map Efc.Core.Arg.var) body) := by
    rw [hrels, Array.getElem?_toList]; exact hrel
  obtain ⟨p', xs, ec, h1, h2, h3, hfb, hrow⟩ :=
    engine_test_row S table hok hA hp hk stable hflow hm hρ hall hAr hq
  refine ⟨p, p', ks, xs, hnum, h1, hcols, h2, fun v i hs r hv => hrow i v r hv ?_⟩
  exact filter_def_means hC hσ hw hφ hc0 href hok0 hoksf hAg hR hcols hin h3 (liftList_some h2) hfb hS hs

/-- **The meaning a caused let needs** (`LetMeansFor … .plus`): where its body holds on
    `withObl σA Γ`, its trigger holds on `σA` for some values that agree on its parameters
    (`hbody`), so it has a row on the output trace (`hrow`, from `kept_let_row`), which `σA` has
    (`hev`). -/
theorem let_means_plus {σA OSt : Str S.voc.toSignature} {Γ : Set (Logic.Obl S.voc)} {t : Efc.Enf.Trigger}
    {e : S.voc.ℰ} {xs : List S.voc.𝕍} {body : UFormula S.voc}
    (hrow : ∀ (v : Val S.voc) i, THolds N σA v i t → ∀ r : List S.voc.𝔻, xs.map v = r.map some →
      ∃ ev ∈ OSt.D i, ev.e = e ∧ ev.args = r)
    (hbody : ∀ v i, body.sat (Logic.withObl σA Γ) v i → ∃ v', (∀ x ∈ xs, v' x = v x) ∧ THolds N σA v' i t)
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = e → ev ∈ OSt.D i → ev ∈ σA.D i) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .plus e xs body := by
  rintro i ds ⟨v, hv, hb⟩
  obtain ⟨v', hag, hT⟩ := hbody v i hb
  have hv' : xs.map v' = ds.map some := by rw [← hv]; exact List.map_congr_left hag
  obtain ⟨ev, hev', he, ha⟩ := hrow v' i hT ds hv'
  exact ⟨ev, Or.inl (hev i ev he hev'), he, ha⟩

/-- **`let_means_plus`'s `hbody` for a `.now` let**: a model of its body on `withObl σA Γ` gives
    one of its formula without the leading existentials (`strip_sat`), on `σA` as it names no
    obligation (`main_trigger_withObl`), where the trigger of its definition holds
    (`now_trigger`); the existentials bind none of the parameters. -/
theorem now_body (hN : DomOk N) (hC : Compat M N) {σA : Str S.voc.toSignature} {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    {f : Efc.Enf.TF} {body : UFormula S.voc} (hf : formula N f = some body)
    (hres : ∀ n ∈ Efc.fNames (Efc.Enf.stripExists f), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    (hok : EnfflashVerified.Ok (S := S) N (Efc.Enf.stripExists f))
    {ctx : Efc.Enf.Ctx} {m : Efc.Enf.LetMap} {vars : Option (List Efc.TVar)} {tr : Efc.Enf.Trigger}
    (hn : Efc.Enf.normalizeTrigger ctx m vars (Efc.Enf.Trigger.make (Efc.Enf.stripExists f)) true = .possible [tr])
    (hpast : Past tr.filter = true) {f' : Efc.Enf.TF} (hmp : Efc.Enf.makePastOnly true tr.filter = .ok f')
    {xs : List S.voc.𝕍} (hdisj : ∀ x ∈ xs, x ∉ (Efc.allExists f).1.map N.var) :
    ∀ v i, body.sat (Logic.withObl σA Γ) v i →
      ∃ v', (∀ x ∈ xs, v' x = v x) ∧ THolds N σA v' i { tr with filter := f' } := by
  intro v i hb
  obtain ⟨φ0, h0, hs⟩ := strip_sat (S := S) (N := N) f hf
  obtain ⟨v', hag, hs'⟩ := hs _ v i hb
  have hσ : φ0.sat σA v' i := (main_trigger_withObl hC h0 hres hΓ hinj hinj' v' i).1 hs'
  exact ⟨v', fun x hx => hag x (hdisj x hx), now_trigger hN hok hn hpast hmp σA v' i ⟨φ0, h0, hσ⟩⟩

/-- The engine's columns of a let are its parameters. -/
theorem engine_cols (hC : Compat M N) {sf : Load.St} (hAg : Agree M sf) :
    ∀ {args : List (Efc.TVar × Option Efc.Ty)} {cols : List ℕ} {ys : List U32},
      ColsIs sf ((args.map fun a => (EF.san a.1.1, a.2.getD a.1.2)).map (·.1)) cols →
      List.Forall₂ (fun k y => u32 k = some y) cols ys → ys = args.map fun a => N.var a.1
  | [], _, _, hc, hy => by cases hc; cases hy; rfl
  | a :: args, _, _, hc, hy => by
    cases hc with
    | cons h1 hc =>
      cases hy with
      | cons h2 hy =>
        have := hAg.var _ _ h1
        rw [h2] at this
        simp only [List.map_cons, Option.some.injEq] at this ⊢
        rw [engine_cols hC hAg hc hy, this, hC.var]

/-- The engine's number of a let is its name's. -/
theorem engine_rel (hC : Compat M N) {sf : Load.St} (hAg : Agree M sf) {x : String} {p : ℕ} {p' : U32}
    (hp : sf.numbers.find (EF.san x) = some p) (hu : u32 p = some p') : p' = N.ev x := by
  have := hAg.rel _ _ hp
  rw [hu, Option.some.injEq] at this
  rw [this, hC.rel]

/-- **A kept `.now` let means what a caused let needs** (`LetMeansFor … .plus`) on
    `withObl σA Γ`: its body's models are its rows. -/
theorem kept_now_let_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    -- the let's body and the trigger of its definition
    {x : String} {f : Efc.Enf.TF} {body : UFormula S.voc} (hf : formula N f = some body)
    (hres : ∀ n ∈ Efc.fNames (Efc.Enf.stripExists f), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    (hokf : EnfflashVerified.Ok (S := S) N (Efc.Enf.stripExists f))
    {ctx : Efc.Enf.Ctx} {m : Efc.Enf.LetMap} {vars : Option (List Efc.TVar)} {tr : Efc.Enf.Trigger}
    (hn : Efc.Enf.normalizeTrigger ctx m vars (Efc.Enf.Trigger.make (Efc.Enf.stripExists f)) true = .possible [tr])
    (hpast : Past tr.filter = true) {f' : Efc.Enf.TF} (hmp : Efc.Enf.makePastOnly true tr.filter = .ok f')
    {args : List (Efc.TVar × Option Efc.Ty)}
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists f).1.map N.var)
    -- its item in the compiler's items and in the program
    {n n' : ℕ} {d0 : EF.LetDef}
    (hsn : (EF.snowTriggerToClause sg letMap { tr with filter := f' }).run n = .ok (d0.clause, n'))
    (hB : n' ≤ B) (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {cbody : Efc.Core.Clause} (hd : Efc.Core.Def.let_ p cols cbody ∈ l.prog.defs)
    (hdef : DefOf s0 sf (.let_ d') (.let_ p cols cbody))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    -- the structure
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i → ev ∈ σA.D i) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .plus (N.ev x) (args.map fun a => N.var a.1) body := by
  have hpar' : d'.params = d0.params := by
    have := congrArg EF.LetDef.params (href.1 d0.clause); simpa using this
  have hname' : d'.name = d0.name := by
    have := congrArg EF.LetDef.name (href.1 d0.clause); simpa using this
  obtain ⟨p', xs, h1, h2, hrow⟩ := kept_let_row S table hok hA hp hk stable hflow hm hAr hC hσ hF hsn hB hpa hpar
    href hok0 hoksf hAg hR hd hdef hS
  obtain ⟨-, hnum, hcols, -⟩ := hdef
  rw [hpar', hpar] at hcols
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols (liftList_some h2)
  rw [hname', hname] at hnum
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  subst hp'
  refine let_means_plus S (hrow := ?_) (now_body S hN hC hΓ hinj hinj' hf hres hokf hn hpast hmp hdisj) hev
  intro v i hT r hv
  rw [← hxs] at hv
  exact hrow v i hT r hv

end EnfflashVerified

namespace EnfflashVerified
open Efc Paper

variable {S : EnfflashCore.Sem V}

theorem itemRef_name {M : EFNames V} {σ : Str S.voc.toSignature} :
    ∀ {it it' : EF.Item}, ItemRef (S := S) M σ it it' → it'.defName = it.defName
  | .let_ d, .let_ d', h => by
    have := congrArg EF.LetDef.name (h.1 d.clause); simpa [EF.Item.defName] using this
  | .table d, .table d', h => by
    have := congrArg EF.TableDef.name (h.1 d.add d.remove); simpa [EF.Item.defName] using this
  | .agg d, .agg d', h => by
    have := congrArg EF.AggLet.name (h.1 d.clause); simpa [EF.Item.defName] using this
  | .top d, .top d', h => by
    have := congrArg EF.TopLet.name (h.1 d.clause); simpa [EF.Item.defName] using this
  | .let_ _, .table _, h | .let_ _, .agg _, h | .let_ _, .top _, h | .table _, .let_ _, h
  | .table _, .agg _, h | .table _, .top _, h | .agg _, .let_ _, h | .agg _, .table _, h
  | .agg _, .top _, h | .top _, .let_ _, h | .top _, .table _, h | .top _, .agg _, h => h.elim

/-- **A kept let of the compiler's items has its counterpart in the program**: the item of the
    program with its name, which `c2_global` relates to an item with the same name, itself. -/
theorem kept_let_ref {M : EFNames V} {σ : Str S.voc.toSignature} {items : List EF.Item} {prog : EF.Program}
    (hnd : (items.map EF.Item.defName).Nodup)
    (href : ∀ it' ∈ prog.items, ∃ it ∈ items, ItemRef (S := S) M σ it it')
    {d0 : EF.LetDef} (hd0 : EF.Item.let_ d0 ∈ items) (hkept : d0.name ∈ prog.items.map EF.Item.defName) :
    ∃ d', EF.Item.let_ d' ∈ prog.items ∧ ItemRef (S := S) M σ (.let_ d0) (.let_ d') := by
  obtain ⟨it', hit', hn'⟩ := List.mem_map.1 hkept
  obtain ⟨it, hit, hr⟩ := href it' hit'
  have hn : it.defName = d0.name := by rw [← itemRef_name hr, hn']
  have heq : it = .let_ d0 := by
    have := List.inj_on_of_nodup_map hnd hit hd0 (by simpa [EF.Item.defName] using hn)
    exact this
  subst heq
  cases it' with
  | let_ d' => exact ⟨d', hit', hr⟩
  | _ => exact hr.elim

/-- **A non-filter let of the program is loaded as a definition**. -/
theorem let_loaded {s0 sf : Load.St} {pg : EF.Program} {l : Efc.Core.Loaded}
    (hitems : ∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, LoadProof.DefOf s0 sf it d) ∨ LoadProof.FilterOf s0 sf it)
    {d' : EF.LetDef} (hd : EF.Item.let_ d' ∈ pg.items) (hnf : d'.isFilter = false) :
    ∃ p cols body, Efc.Core.Def.let_ p cols body ∈ l.prog.defs ∧
      LoadProof.DefOf s0 sf (.let_ d') (.let_ p cols body) := by
  rcases hitems _ hd with ⟨d, hdm, hdef⟩ | hf
  · cases d with
    | let_ p cols body => exact ⟨p, cols, body, hdm, hdef⟩
    | _ => simp [LoadProof.DefOf] at hdef
  · simp [LoadProof.FilterOf, hnf] at hf

/-- **A table of the compiler's items has its counterpart in the program** (compression keeps
    every item that is not a let). -/
theorem kept_table_ref {M : EFNames V} {σ : Str S.voc.toSignature} {items : List EF.Item} {prog : EF.Program}
    (hnd : (items.map EF.Item.defName).Nodup)
    (href : ∀ it' ∈ prog.items, ∃ it ∈ items, ItemRef (S := S) M σ it it')
    (hkeep : ∀ it ∈ items, (∀ d, it ≠ .let_ d) → it.defName ∈ prog.items.map EF.Item.defName)
    {d0 : EF.TableDef} (hd0 : EF.Item.table d0 ∈ items) :
    ∃ d', EF.Item.table d' ∈ prog.items ∧ ItemRef (S := S) M σ (.table d0) (.table d') := by
  obtain ⟨it', hit', hn'⟩ := List.mem_map.1 (hkeep _ hd0 (fun d h => by cases h))
  obtain ⟨it, hit, hr⟩ := href it' hit'
  have hn : it.defName = d0.name := by rw [← itemRef_name hr, hn']; rfl
  have heq : it = .table d0 := by
    have := List.inj_on_of_nodup_map hnd hit hd0 (by simpa [EF.Item.defName] using hn)
    exact this
  subst heq
  cases it' with
  | table d' => exact ⟨d', hit', hr⟩
  | _ => exact hr.elim

/-- **A table of the program is loaded as a definition**. -/
theorem table_loaded {s0 sf : Load.St} {pg : EF.Program} {l : Efc.Core.Loaded}
    (hitems : ∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, LoadProof.DefOf s0 sf it d) ∨ LoadProof.FilterOf s0 sf it)
    {d' : EF.TableDef} (hd : EF.Item.table d' ∈ pg.items) (hlag : d'.lagged = false) :
    ∃ p cols add rm, Efc.Core.Def.table p cols add rm ∈ l.prog.defs ∧
      LoadProof.DefOf s0 sf (.table d') (.table p cols add rm) := by
  rcases hitems _ hd with ⟨d, hdm, hdef⟩ | hf
  · cases d with
    | table p cols add rm => exact ⟨p, cols, add, rm, hdm, hdef⟩
    | lagged => simp [LoadProof.DefOf, hlag] at hdef
    | _ => simp [LoadProof.DefOf] at hdef
  · simp [LoadProof.FilterOf] at hf

/-- **The plus direction against the switch**: where the closure of a `.now` let's switch formula
    holds on `withObl σA Γ`, its trigger holds on `σA` for values that agree on the parameters. -/
theorem switch_body_trigger (hN : DomOk N) (hC : Compat M N) {σA : Str S.voc.toSignature}
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {zs : List Efc.TVar} {body : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) (t.toFormula true)) = some body)
    {xs : List S.voc.𝕍} (hdisj : ∀ x ∈ xs, x ∉ zs.map N.var) :
    ∀ v i, body.sat (Logic.withObl σA Γ) v i → ∃ v', (∀ x ∈ xs, v' x = v x) ∧ THolds N σA v' i t := by
  intro v i hs
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) zs _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  obtain ⟨v', hag, hβs⟩ := (hsem _ i).1 v hs
  have hβσ : β.sat σA v' i := (main_trigger_withObl hC hβ hres hΓ hinj hinj' v' i).1 hβs
  refine ⟨v', fun x hx => hag x (hdisj x hx), ?_⟩
  have := (toF_true_iff (S := S) hN htok σA v' i).1 ⟨β, hβ, hβσ⟩
  exact this

/-- **The minus direction against the switch**: where the trigger of a `.now` let holds on `σA`,
    the closure of its switch formula holds on `withObl σA Γ`, at the same valuation; the
    closed variables have values (`switch_bound`). -/
theorem switch_trigger_body (hN : DomOk N) (hC : Compat M N) {σA : Str S.voc.toSignature}
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} (hbinds : EF.switchBinds args t = true) {body : UFormula S.voc}
    (hb : formula N (((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (t.toFormula true)) = some body)
    (w : Val S.voc) (i : ℕ) (hs : THolds N σA w i t) : body.sat (Logic.withObl σA Γ) w i := by
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) _ _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  have hT := (toF_true_iff (S := S) hN htok σA w i).2 hs
  obtain ⟨β', hβ', hβs⟩ := hT
  rw [hβ, Option.some.injEq] at hβ'; subst hβ'
  have hβo : β.sat (Logic.withObl σA Γ) w i := (main_trigger_withObl hC hβ hres hΓ hinj hinj' w i).2 hβs
  exact (hsem _ i).2 w (switch_bound hbinds hs) hβo

end EnfflashVerified

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **A kept `.now` let means its switch** on `withObl σA Γ`, in the direction its obligation
    needs: for `.plus` (caused) the models of the closure of its switch formula are rows, for
    `.minus` (suppressed, exact and binding) its rows are models. -/
theorem kept_now_switch_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {x : String} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {body : UFormula S.voc}
    (hb : formula N (((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (t.toFormula true)) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    {n n' : ℕ} {d0 : EF.LetDef}
    (hsn : (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n'))
    (hB : n' ≤ B) (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {cbody : Efc.Core.Clause} (hd : Efc.Core.Def.let_ p cols cbody ∈ l.prog.defs)
    (hdef : DefOf s0 sf (.let_ d') (.let_ p cols cbody))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) (sgn : Sign)
    (hexact : sgn = .minus → EF.filterWeaker false t.filter = true ∧
      t.guards.all (·.all EF.exactGuard) = true ∧ EF.switchBinds args t = true)
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) body := by
  have hpar' : d'.params = d0.params := by
    have := congrArg EF.LetDef.params (href.1 d0.clause); simpa using this
  have hname' : d'.name = d0.name := by
    have := congrArg EF.LetDef.name (href.1 d0.clause); simpa using this
  have hdef' := hdef
  obtain ⟨-, hnum, hcols, -⟩ := hdef'
  rw [hpar', hpar] at hcols
  rw [hname', hname] at hnum
  cases sgn with
  | plus =>
    obtain ⟨p', xs, h1, h2, hrow⟩ := kept_let_row S table hok hA hp hk stable hflow hm hAr hC hσ hF hsn hB hpa
      hpar href hok0 hoksf hAg hR hd hdef hS
    have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols (liftList_some h2)
    have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
    subst hp'
    refine let_means_plus S (hrow := ?_) (switch_body_trigger hN hC hΓ hinj hinj' htok hres hb hdisj)
      (fun i ev he h => (hev i ev he).1 h)
    intro v i hT r hv
    rw [← hxs] at hv
    exact hrow v i hT r hv
  | minus =>
    obtain ⟨hwf, hex, hbinds⟩ := hexact rfl
    obtain ⟨p', xs, h1, h2, hrow⟩ := kept_let_row_rev S table hok hA hp hk stable hflow hm hAr hC hσ hsn hwf hex
      hφf href hok0 hoksf hAg hR hd hdef hS
    have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols (liftList_some h2)
    have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
    subst hp'
    rintro i ds ⟨ev, hevD, he, ha⟩
    have hevO : ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i := by
      have h1 := (Logic.withObl_agree (fun o ho => he ▸ hxo o ho)).1 hevD
      exact (hev i ev he).2 h1
    obtain ⟨w, hw, hT⟩ := hrow i ev hevO he
    refine ⟨w, by rw [← hxs, hw, ha], ?_⟩
    exact switch_trigger_body hN hC hΓ hinj hinj' htok hres hbinds hb w i hT

/-- **A kept forced filter let means its switch, plus direction**: where the closure of its
    switch formula holds on `withObl σA Γ`, it has a row there. -/
theorem kept_filter_switch_plus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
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
    (hw : EF.filterWeaker true (EF.triggerFormula t) = true)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {d0 d' : EF.LetDef} (hc0 : d0.clause = { patterns := [], filter := EF.filterOf (EF.triggerFormula t) })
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
  obtain ⟨p, p', ks, xs, hnum, h1, hcols, h2, hrow⟩ := kept_filter_row S table hok hA hp hk stable hflow hm hAr
    hC hσ hw hφ hc0 href hok0 hoksf hAg hR hrels hfo hS
  rw [hpar', hpar] at hcols
  rw [hname', hname] at hnum
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols (liftList_some h2)
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  subst hp'
  refine let_means_plus S (hrow := ?_) (switch_body_trigger hN hC hΓ hinj hinj' htok hres hb hdisj)
    (fun i ev he h => (hev i ev he).1 h)
  intro v i hT r hv
  rw [← hxs] at hv
  exact hrow v i hT r hv

/-- **A row of a kept exact forced filter let on the output trace is a model of its trigger** on
    `σA`. -/
theorem kept_filter_row_rev (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hwf : EF.filterWeaker false (EF.triggerFormula t) = true)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {d0 d' : EF.LetDef} (hc0 : d0.clause = { patterns := [], filter := EF.filterOf (EF.triggerFormula t) })
    (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList) (hfo : LoadProof.FilterOf s0 sf (.let_ d'))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) :
    ∃ (p : ℕ) (p' : U32) (ks : List ℕ) (xs : alloc.vec.Vec U32), sf.numbers.find d'.name = some p ∧
      u32 p = some p' ∧ ColsIs sf (d'.params.map (·.1)) ks ∧ liftList u32 ks = some xs ∧
      ∀ i (ev : Paper.Event S.voc.toSignature), ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i →
        ev.e = p' → ∃ w : Val S.voc, xs.val.map w = ev.args.map some ∧ THolds N σA w i t := by
  obtain ⟨-, p, args, cbody, hnum, hrel, hin, ks, rfl, hcols⟩ := hfo
  have hq : l.rels[p]? = some (.test (ks.map Efc.Core.Arg.var) cbody) := by
    rw [hrels, Array.getElem?_toList]; exact hrel
  obtain ⟨p', xs, ec, h1, h2, h3, hrow⟩ :=
    engine_test_row_rev S table hok hA hp hk stable hflow hm hρ hall hAr hq
  have hL := loaded_of_in hok0 hoksf hAg hR hin h3
  refine ⟨p, p', ks, xs, hnum, h1, hcols, h2, fun i ev hev he => ?_⟩
  obtain ⟨v, hv, hs⟩ := hrow i ev hev he
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF hs
  have hE := loaded_ref_eholds href.2 hL hS hc
  rw [hc0] at hE
  have hφs : φ.sat σA w i := filterOf_stronger hC hσ hwf hφ w i hE.2
  refine ⟨w, by rw [← hv]; exact List.map_congr_left hw, ?_⟩
  exact ((trig_ok (S := S) htok).2.1 σA w i).1 ⟨φ, hφ, hφs⟩

/-- **A kept exact forced filter let means its switch, minus direction.** -/
theorem kept_filter_switch_minus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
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
    (hwf : EF.filterWeaker false (EF.triggerFormula t) = true)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {d0 d' : EF.LetDef} (hc0 : d0.clause = { patterns := [], filter := EF.filterOf (EF.triggerFormula t) })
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
  obtain ⟨p, p', ks, xs, hnum, h1, hcols, h2, hrow⟩ := kept_filter_row_rev S table hok hA hp hk stable hflow hm hAr
    hN hC hσ htok hwf hφ hc0 href hok0 hoksf hAg hR hrels hfo hS
  rw [hpar', hpar] at hcols
  rw [hname', hname] at hnum
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols (liftList_some h2)
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  subst hp'
  rintro i ds ⟨ev, hevD, he, ha⟩
  have hevO : ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i :=
    (hev i ev he).2 ((Logic.withObl_agree (fun o ho => he ▸ hxo o ho)).1 hevD)
  obtain ⟨w, hw, hT⟩ := hrow i ev hevO he
  refine ⟨w, by rw [← hxs, hw, ha], ?_⟩
  exact switch_trigger_body hN hC hΓ hinj hinj' htok hres hbinds hb w i hT

/-- **A kept filter let with a snow clause has a row on the output trace where its trigger holds.** -/
theorem kept_snow_filter_row (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {n n' : ℕ} {d0 : EF.LetDef} (hsn : (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n'))
    (hB : n' ≤ B) {args : List (Efc.TVar × Option Efc.Ty)}
    (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)))
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList) (hfo : LoadProof.FilterOf s0 sf (.let_ d'))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) :
    ∃ (p : ℕ) (p' : U32) (ks : List ℕ) (xs : alloc.vec.Vec U32), sf.numbers.find d'.name = some p ∧ u32 p = some p' ∧
      ColsIs sf (d'.params.map (·.1)) ks ∧ liftList u32 ks = some xs ∧
      ∀ (v : Val S.voc) i, THolds N σA v i t → ∀ r : List S.voc.𝔻, xs.val.map v = r.map some →
        ∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = p' ∧ ev.args = r := by
  obtain ⟨-, p, args', body, hnum, hrel, hin, ks, rfl, hcols⟩ := hfo
  have hq : l.rels[p]? = some (.test (ks.map Efc.Core.Arg.var) body) := by
    rw [hrels, Array.getElem?_toList]; exact hrel
  obtain ⟨p', xs, ec, h1, h2, h3, hfb, hrow⟩ :=
    engine_test_row S table hok hA hp hk stable hflow hm hρ hall hAr hq
  refine ⟨p, p', ks, xs, hnum, h1, hcols, h2, fun v i hs r hv => hrow i v r hv ?_⟩
  exact snow_filter_def_means hC hσ hF hsn hB hpa hpar href hok0 hoksf hAg hR hcols hin h3
    (liftList_some h2) hfb hS hs

/-- **A kept filter let with a snow clause means its switch, plus direction.** -/
theorem kept_snow_filter_switch_plus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {x : String} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {body : UFormula S.voc}
    (hb : formula N (((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (t.toFormula true)) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    {n n' : ℕ} {d0 : EF.LetDef}
    (hsn : (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n'))
    (hB : n' ≤ B) (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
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
  obtain ⟨p, p', ks, xs, hnum, h1, hcols, h2, hrow⟩ := kept_snow_filter_row S table hok hA hp hk stable hflow hm
    hAr hC hσ hF hsn hB hpa hpar href hok0 hoksf hAg hR hrels hfo hS
  rw [hpar', hpar] at hcols
  rw [hname', hname] at hnum
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols (liftList_some h2)
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  subst hp'
  refine let_means_plus S (hrow := ?_) (switch_body_trigger hN hC hΓ hinj hinj' htok hres hb hdisj)
    (fun i ev he h => (hev i ev he).1 h)
  intro v i hT r hv
  rw [← hxs] at hv
  exact hrow v i hT r hv

/-- **A kept exact filter let with a snow clause means its switch, minus direction.** -/
theorem kept_snow_filter_switch_minus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {x : String} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} (hbinds : EF.switchBinds args t = true) {body : UFormula S.voc}
    (hb : formula N (((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (t.toFormula true)) = some body)
    {n n' : ℕ} {d0 : EF.LetDef} (hsn : (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n'))
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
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
  have hT := snowTriggerToClause_exact hC hσ hsn hwf hex hφf w i hE
  refine ⟨w, ?_, switch_trigger_body hN hC hΓ hinj hinj' htok hres hbinds hb w i hT⟩
  rw [← hxs, ← ha, ← hv]; exact List.map_congr_left hw

/-- **A kept filter let with an exact snow clause (`snowExactTriggerToClause`) means its switch,
    minus direction.** -/
theorem kept_snowx_filter_switch_minus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {x : String} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} (hbinds : EF.switchBinds args t = true) {body : UFormula S.voc}
    (hb : formula N (((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (t.toFormula true)) = some body)
    {n n' : ℕ} {d0 : EF.LetDef} (hsn : (EF.snowExactTriggerToClause sg letMap t).run n = .ok (d0.clause, n'))
    (hwf : EF.filterWeaker false t.filter = true)
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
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
  have hT := snowExactTriggerToClause_exact hC hσ hsn hwf hφf hE
  refine ⟨w, ?_, switch_trigger_body hN hC hΓ hinj hinj' htok hres hbinds hb w i hT⟩
  rw [← hxs, ← ha, ← hv]; exact List.map_congr_left hw

end EnfflashVerified
