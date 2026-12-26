/-
  C3 for tables: a kept `once` table means its switch (`◆_I` of its trigger, closed) on
  `withObl σA Γ`, in the direction its obligation needs (`kept_once_switch_plus`).

  The engine's window of the table is taken as a hypothesis (`hwin`): that the loader gives the
  engine the table's window (`winNat`), which is the interval of its formula (`interval_window`).
-/
import Proof.Compiler.KeptLet
import Proof.Compiler.Window
import Proof.Compiler.NegComplete

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace

variable {V : Type} [Vals V]

/-- A formula closed by `∃` has a translation only if its body has one. -/
theorem foldr_ex_some {N : Names Efc.TVar V} {S : Sem V} :
    ∀ (zs : List Efc.TVar) {f : Enf.TF} {ψ : UFormula S.voc},
      formula N (zs.foldr (fun x f => Enf.mkF (.exists x f)) f) = some ψ → ∃ φ, formula (S := S) N f = some φ
  | [], f, ψ, h => ⟨ψ, h⟩
  | z :: zs, f, ψ, h => by
    simp only [List.foldr_cons, Enf.mkF, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨φ, hφ, -⟩ := h
    exact foldr_ex_some zs hφ

/-- **The left side of a `since` switch** (`l.toFormula false`, `g → f`): where it and the guards
    hold, so does the filter. -/
theorem toF_false_imp {S : Sem V} {N : Names Efc.TVar V} (hN : DomOk N) {t : Enf.Trigger}
    (h : TOk (S := S) N t) {σ : Str S.voc.toSignature} {w : Val S.voc} {i : ℕ}
    (hs : T (S := S) N (t.toFormula false) σ w i) (hg : t.guards = [] ∨ GS N t.guards σ w i) :
    T N t.filter σ w i := by
  rcases hg with hg | hg
  · have he : t.toFormula false = Efc.acSimplify (Efc.pushNegs true t.filter) := by
      unfold Enf.Trigger.toFormula; simp [hg]
    rw [he] at hs
    obtain ⟨o1, s1, -⟩ := T_pushNegs (S := S) (N := N) h.2
    obtain ⟨-, s2, -⟩ := T_acs hN o1
    exact (s1 σ w i).1 ((s2 σ w i).1 hs)
  · exact ((toF_ok (S := S) hN h false).2.2 σ w i hg).1 hs

/-- **A row that the left side of a `since` switch keeps is not removed**: where `g → f` holds (and
    the guards' variables are columns), the exact remove clause does not hold. -/
theorem since_rm_ref' {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V} (hC : Compat M N)
    {σA σP σC : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {l : Efc.Enf.Trigger} {c : EF.EClause}
    (ht : EF.triggerToClause { l with filter := EF.simplifyNeg l.filter } = .ok c)
    (hwf : EF.filterWeaker false (EF.simplifyNeg l.filter) = true)
    (hex : l.guards.all (·.all EF.exactGuard) = true)
    {φl φn : UFormula S.voc} (hφl : formula N l.filter = some φl)
    (hφn : formula N (EF.simplifyNeg l.filter) = some φn)
    {xs : List U32} (hfv : ∀ y ∈ φl.fv, y ∈ xs)
    (hgfv : ∀ g ∈ l.guards, ∀ f ∈ g, ∀ φ : UFormula S.voc, formula N f = some φ → ∀ y ∈ φ.fv, y ∈ xs)
    {Y : Set S.voc.𝕍} {c' : EF.EClause} (href : Ref M σA Y c c')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c'))
    {v : Val S.voc} {k : ℕ} (hk : (l.guards = [] ∨ GS N l.guards σA v k) → T N l.filter σA v k) :
    ¬ (Mean.letF (clauseBack S ec) xs).sat σC v k := by
  intro hs
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF hs
  obtain ⟨hgw, φ', hφ', hn⟩ := triggerToClause_exact hC hσ ht hwf hex hφn w k (loaded_ref_eholds href hL hS hc)
  have hgv : l.guards = [] ∨ GS N l.guards σA v k := by
    rcases hgw with h | ⟨g, hg, hall⟩
    · exact .inl h
    · refine .inr ⟨g, hg, fun f hf => ?_⟩
      obtain ⟨φ, hφ, hsφ⟩ := hall f hf
      exact ⟨φ, hφ, (Mean.sat_congr φ σA w v k fun y hy => hw y (hgfv g hg f hf φ hφ y hy)).1 hsφ⟩
  obtain ⟨φ'', hφ'', hp⟩ := hk hgv
  rw [hφl] at hφ''; cases hφ''
  apply simplifyNeg_sound l.filter hφ' hn hφl
  exact (Mean.sat_congr φl σA w v k fun y hy => hw y (hfv y hy)).2 hp

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **A kept `once` table means its switch, plus direction**: where `∃z̄. ◆_I φ` holds on
    `withObl σA Γ` (`φ` its trigger's formula), it has a row there. -/
theorem kept_once_switch_plus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {x : String} {iv : Efc.Interval} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {body : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) (Enf.mkF (.once iv (t.toFormula true)))) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ zs.map N.var)
    {d0 d' : EF.TableDef} (hta : EF.triggerToClause t = .ok d0.add) (hrm0 : d0.remove = none)
    (hw0 : d0.window = EF.intervalToWindow iv)
    (hcolsd : d0.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.table p cols add rm))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    (hwin : ∀ p', u32 p = some p' → winOf ws p' = winNat d'.window)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i)) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .plus (N.ev x) (args.map fun a => N.var a.1) body := by
  -- the formula: `∃z̄. ◆_I β`
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨φo, hφo⟩ := foldr_ex_some zs hb
  have hφo' := hφo
  simp only [Enf.mkF, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφo'
  obtain ⟨I, hI, β', hβ', hφeq⟩ := hφo'
  rw [hβ, Option.some.injEq] at hβ'; subst hβ'
  simp only [Option.some.injEq] at hφeq; subst hφeq
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) zs _ hφo
  rw [hb, Option.some.injEq] at hψ; subst hψ
  -- the item
  have hsame := href.1 d0.add d0.remove
  have hcols' : d'.columns = d0.columns := by have := congrArg EF.TableDef.columns hsame; simpa using this
  have hname' : d'.name = d0.name := by have := congrArg EF.TableDef.name hsame; simpa using this
  have hwin' : d'.window = d0.window := by have := congrArg EF.TableDef.window hsame; simpa using this
  have hrm' : d'.remove = none := by
    have h3 := href.2.2; rw [hrm0] at h3
    cases hr : d'.remove with
    | none => rfl
    | some _ => rw [hr] at h3; exact h3.elim
  obtain ⟨-, hnum, hcols, hin, -, hrmof⟩ := hdef
  have hrmn : rm = none := by
    rw [hrm'] at hrmof
    cases rm with
    | none => rfl
    | some _ => exact hrmof.elim
  subst hrmn
  obtain ⟨p', xs, ea, er, h1, h2, h3, h4, hbd, -, hrows⟩ :=
    engine_table_rows S table hok hA hp hk stable hflow hm hρ hall hAr hd
  have her : er = none := by simpa [liftOpt] using h4.symm
  subst her
  have hcols2 := hcols
  rw [hcols', hcolsd] at hcols2
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols2 (liftList_some h2)
  rw [hname', hname] at hnum
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  -- the window is the interval
  obtain ⟨hle, hIeq⟩ := interval_window hI
  have hW : winOf ws p' = winNat (EF.intervalToWindow iv) := by rw [hwin p' h1, hwin', hw0]
  rintro i ds ⟨v, hv, hs⟩
  obtain ⟨v', hag, hos⟩ := (hsem _ i).1 v hs
  obtain ⟨j, hji, hIj, hβj, -⟩ := hos
  have hβσ : β.sat σA v' j := (main_trigger_withObl hC hβ hres hΓ hinj hinj' v' j).1 hβj
  have hT := (toF_true_iff (S := S) hN htok σA v' j).1 ⟨β, hβ, hβσ⟩
  have hIP : σP.τ i - σP.τ j ∈ I := by
    have : (Logic.withObl σA Γ).τ = σP.τ := by rw [Logic.withObl_τ, hτA]
    rw [← this]; exact hIj
  have hsince := once_def_means hC hσ hτ hta href hok0 hoksf hAg hR hcols hin h3 (liftList_some h2) hbd hS
    hji hIP hT
  have hv' : xs.val.map v' = ds.map some := by
    rw [hxs, ← hv]; exact List.map_congr_left fun y hy => hag y (hdisj y hy)
  obtain ⟨ev, hevO, he, ha⟩ := (hrows i ds).2 ⟨v', hv', by
    rw [hW]; unfold Mean.winF; rw [dif_pos hle, ← hIeq]; exact hsince⟩
  subst hp'
  exact ⟨ev, Logic.withObl_sub ((hev i ev he).1 hevO), he, ha⟩

/-- **A kept `since` table means its switch, plus direction**: where `∃z̄. (g → f) S_I ψ` holds on
    `withObl σA Γ` (the left and right sides of its triggers), it has a row there. -/
theorem kept_since_switch_plus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {x : String} {iv : Efc.Interval} {lt rt : Efc.Enf.Trigger}
    (hltok : TOk (S := S) N lt) (hrtok : TOk (S := S) N rt)
    (hresl : ∀ n ∈ Efc.fNames (lt.toFormula false), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    (hresr : ∀ n ∈ Efc.fNames (rt.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {body : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f))
      (Enf.mkF (.since .N iv (lt.toFormula false) (rt.toFormula true)))) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ zs.map N.var)
    {d0 d' : EF.TableDef} {rm0 : EF.EClause}
    (hvars : ((Efc.F.allVars lt.filter).all fun x => args.any (·.1.1 == x.1)) = true)
    (hgvars : ((lt.guards.flatten.flatMap Efc.F.allVars).all fun x => args.any (·.1.1 == x.1)) = true)
    (hwf : EF.filterWeaker false (EF.simplifyNeg lt.filter) = true)
    (hex : lt.guards.all (·.all EF.exactGuard) = true)
    (htl : EF.triggerToClause { lt with filter := EF.simplifyNeg lt.filter } = .ok rm0)
    {φn : UFormula S.voc} (hφn : formula N (EF.simplifyNeg lt.filter) = some φn)
    (hrm0 : d0.remove = some rm0) (hta : EF.triggerToClause rt = .ok d0.add)
    (hw0 : d0.window = EF.intervalToWindow iv)
    (hcolsd : d0.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.table p cols add rm))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hSr : ∀ rm', d'.remove = some rm' → ∀ i, SameAt M σA σP i (EF.clauseNames rm'))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    (hwin : ∀ p', u32 p = some p' → winOf ws p' = winNat d'.window)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i)) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .plus (N.ev x) (args.map fun a => N.var a.1) body := by
  -- the formula: `∃z̄. βl S_I βr`
  obtain ⟨βl, hβl⟩ := (toF_ok (S := S) hN hltok false).1.2
  obtain ⟨βr, hβr⟩ := (toF_ok (S := S) hN hrtok true).1.2
  obtain ⟨φo, hφo⟩ := foldr_ex_some zs hb
  have hφo' := hφo
  simp only [Enf.mkF, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφo'
  obtain ⟨I, hI, βl', hβl', βr', hβr', hφeq⟩ := hφo'
  rw [hβl, Option.some.injEq] at hβl'; subst hβl'
  rw [hβr, Option.some.injEq] at hβr'; subst hβr'
  simp only [Option.some.injEq] at hφeq; subst hφeq
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) zs _ hφo
  rw [hb, Option.some.injEq] at hψ; subst hψ
  obtain ⟨φl, hφl⟩ := hltok.2.2
  -- the item
  have hsame := href.1 d0.add d0.remove
  have hcols' : d'.columns = d0.columns := by have := congrArg EF.TableDef.columns hsame; simpa using this
  have hname' : d'.name = d0.name := by have := congrArg EF.TableDef.name hsame; simpa using this
  have hwin' : d'.window = d0.window := by have := congrArg EF.TableDef.window hsame; simpa using this
  obtain ⟨rm', hrm'⟩ : ∃ rm', d'.remove = some rm' := by
    have h3 := href.2.2; rw [hrm0] at h3
    cases hr : d'.remove with
    | none => rw [hr] at h3; exact h3.elim
    | some c => exact ⟨c, rfl⟩
  have hrr : Ref M σA (itemY (S := S) M (.table d0)) rm0 rm' := by
    have h3 := href.2.2; rw [hrm0, hrm'] at h3; exact h3
  obtain ⟨-, hnum, hcols, hin, -, hrmof⟩ := hdef
  rw [hrm'] at hrmof
  obtain ⟨rmc, rfl, hinr⟩ : ∃ rmc, rm = some rmc ∧ LoadedIn s0 sf rm' [] rmc := by
    cases rm with
    | none => exact hrmof.elim
    | some c => exact ⟨c, rfl, hrmof⟩
  obtain ⟨p', xs, ea, er, h1, h2, h3, h4, hbd, -, hrows⟩ :=
    engine_table_rows S table hok hA hp hk stable hflow hm hρ hall hAr hd
  obtain ⟨el, hll, rfl⟩ : ∃ el, liftClause rmc = some el ∧ er = some el := by
    simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
    obtain ⟨el, hel, rfl⟩ := h4; exact ⟨el, hel, rfl⟩
  have hxs2 := liftList_some h2
  have hcols2 := hcols
  rw [hcols', hcolsd] at hcols2
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols2 hxs2
  rw [hname', hname] at hnum
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  -- the columns cover the left side's variables
  have hcolvar : ∀ y : Efc.TVar, (args.any (·.1.1 == y.1)) = true → N.var y ∈ xs.val := by
    intro y hy
    obtain ⟨a, ha, hay⟩ := List.any_eq_true.1 hy
    have hay : a.1.1 = y.1 := beq_iff_eq.1 hay
    have hq : EF.san y.1 ∈ d'.columns.map (·.1) := by
      rw [table_cols_eq href, hcolsd, List.map_map, List.mem_map]
      exact ⟨a, ha, by simp [hay]⟩
    rw [← hC.var y]
    exact col_of_name hAg hcols hxs2 hq
  have hfv : ∀ y ∈ φl.fv, y ∈ xs.val := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := formula_all lt.filter hφl y hy
    exact hcolvar z (List.all_eq_true.1 hvars z hz)
  have hgfv : ∀ g ∈ lt.guards, ∀ f ∈ g, ∀ φ : UFormula S.voc, formula N f = some φ → ∀ y ∈ φ.fv, y ∈ xs.val := by
    intro g hg f hf φ hφ y hy
    obtain ⟨z, hz, rfl⟩ := formula_all f hφ y hy
    exact hcolvar z (List.all_eq_true.1 hgvars z
      (List.mem_flatMap.2 ⟨f, List.mem_flatten.2 ⟨g, hg, hf⟩, hz⟩))
  -- the window is the interval
  obtain ⟨hle, hIeq⟩ := interval_window hI
  have hW : winOf ws p' = winNat (EF.intervalToWindow iv) := by rw [hwin p' h1, hwin', hw0]
  rintro i ds ⟨v, hv, hs⟩
  obtain ⟨v', hag, hos⟩ := (hsem _ i).1 v hs
  obtain ⟨j, hji, hIj, hβj, hβk⟩ := hos
  have hT := (toF_true_iff (S := S) hN hrtok σA v' j).1
    ⟨βr, hβr, (main_trigger_withObl hC hβr hresr hΓ hinj hinj' v' j).1 hβj⟩
  have hIP : σP.τ i - σP.τ j ∈ I := by
    have : (Logic.withObl σA Γ).τ = σP.τ := by rw [Logic.withObl_τ, hτA]
    rw [← this]; exact hIj
  have hadd := trigger_letF_ref hC hσ hta href.2.1.1 (loaded_of_in hok0 hoksf hAg hR hin h3) hS hbd
    (table_hcols hoksf hAg href hcols hxs2) hT
  have hrmk : ∀ k, j < k → k ≤ i →
      (UFormula.neg (Mean.rmF xs.val (some (clauseBack S el)))).sat
        (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v' k := by
    intro k h1k h2k
    have hL : T (S := S) N (lt.toFormula false) σA v' k :=
      ⟨βl, hβl, (main_trigger_withObl hC hβl hresl hΓ hinj hinj' v' k).1 (hβk k h1k h2k)⟩
    exact since_rm_ref' hC hσ htl hwf hex hφl hφn hfv hgfv hrr (loaded_of_in hok0 hoksf hAg hR hinr hll)
      (hSr rm' hrm') (fun hg => toF_false_imp hN hltok hL hg)
  have hv' : xs.val.map v' = ds.map some := by
    rw [hxs, ← hv]; exact List.map_congr_left fun y hy => hag y (hdisj y hy)
  obtain ⟨ev, hevO, he, ha⟩ := (hrows i ds).2 ⟨v', hv', by
    rw [hW]; unfold Mean.winF; rw [dif_pos hle, ← hIeq]
    exact ⟨j, hji, by rw [hτ]; exact hIP, hadd, hrmk⟩⟩
  subst hp'
  exact ⟨ev, Logic.withObl_sub ((hev i ev he).1 hevO), he, ha⟩

/-- **A kept exact `since` table means its switch, minus direction**: each of its rows on
    `withObl σA Γ` is a model of `∃z̄. (g → f) S_I ψ`. -/
theorem kept_since_switch_minus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {x : String} {iv : Efc.Interval} {lt rt : Efc.Enf.Trigger}
    (hltok : TOk (S := S) N lt) (hrtok : TOk (S := S) N rt)
    (hresl : ∀ n ∈ Efc.fNames (lt.toFormula false), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    (hresr : ∀ n ∈ Efc.fNames (rt.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {body : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f))
      (Enf.mkF (.since .N iv (lt.toFormula false) (rt.toFormula true)))) = some body)
    (hzs : ∀ z ∈ zs, z ∈ (Efc.fv (rt.toFormula true)).filter (fun x => !(args.map (·.1)).contains x))
    {d0 d' : EF.TableDef} {rm0 : EF.EClause}
    (hvars : ((Efc.F.allVars lt.filter).all fun x => args.any (·.1.1 == x.1)) = true)
    (hgvars : ((lt.guards.flatten.flatMap Efc.F.allVars).all fun x => args.any (·.1.1 == x.1)) = true)
    (htl : EF.triggerToClause { lt with filter := EF.simplifyNeg lt.filter } = .ok rm0)
    {φn : UFormula S.voc} (hφn : formula N (EF.simplifyNeg lt.filter) = some φn)
    (hrm0 : d0.remove = some rm0) (hta : EF.triggerToClause rt = .ok d0.add)
    (hwfr : EF.filterWeaker false rt.filter = true) (hexr : rt.guards.all (·.all EF.exactGuard) = true)
    (hbinds : EF.switchBinds args rt = true)
    {φr : UFormula S.voc} (hφr : formula N rt.filter = some φr)
    (hw0 : d0.window = EF.intervalToWindow iv)
    (hcolsd : d0.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.table p cols add rm))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hSr : ∀ rm', d'.remove = some rm' → ∀ i, SameAt M σA σP i (EF.clauseNames rm'))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    (hwin : ∀ p', u32 p = some p' → winOf ws p' = winNat d'.window)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .minus (N.ev x) (args.map fun a => N.var a.1) body := by
  -- the formula: `∃z̄. βl S_I βr`
  obtain ⟨βl, hβl⟩ := (toF_ok (S := S) hN hltok false).1.2
  obtain ⟨βr, hβr⟩ := (toF_ok (S := S) hN hrtok true).1.2
  obtain ⟨φo, hφo⟩ := foldr_ex_some zs hb
  have hφo' := hφo
  simp only [Enf.mkF, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφo'
  obtain ⟨I, hI, βl', hβl', βr', hβr', hφeq⟩ := hφo'
  rw [hβl, Option.some.injEq] at hβl'; subst hβl'
  rw [hβr, Option.some.injEq] at hβr'; subst hβr'
  simp only [Option.some.injEq] at hφeq; subst hφeq
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) zs _ hφo
  rw [hb, Option.some.injEq] at hψ; subst hψ
  obtain ⟨φl, hφl⟩ := hltok.2.2
  -- the item
  have hsame := href.1 d0.add d0.remove
  have hcols' : d'.columns = d0.columns := by have := congrArg EF.TableDef.columns hsame; simpa using this
  have hname' : d'.name = d0.name := by have := congrArg EF.TableDef.name hsame; simpa using this
  have hwin' : d'.window = d0.window := by have := congrArg EF.TableDef.window hsame; simpa using this
  obtain ⟨rm', hrm'⟩ : ∃ rm', d'.remove = some rm' := by
    have h3 := href.2.2; rw [hrm0] at h3
    cases hr : d'.remove with
    | none => rw [hr] at h3; exact h3.elim
    | some c => exact ⟨c, rfl⟩
  have hrr : Ref M σA (itemY (S := S) M (.table d0)) rm0 rm' := by
    have h3 := href.2.2; rw [hrm0, hrm'] at h3; exact h3
  obtain ⟨-, hnum, hcols, hin, -, hrmof⟩ := hdef
  rw [hrm'] at hrmof
  obtain ⟨rmc, rfl, hinr⟩ : ∃ rmc, rm = some rmc ∧ LoadedIn s0 sf rm' [] rmc := by
    cases rm with
    | none => exact hrmof.elim
    | some c => exact ⟨c, rfl, hrmof⟩
  obtain ⟨p', xs, ea, er, h1, h2, h3, h4, hbd, hbr, hrows⟩ :=
    engine_table_rows S table hok hA hp hk stable hflow hm hρ hall hAr hd
  obtain ⟨el, hll, rfl⟩ : ∃ el, liftClause rmc = some el ∧ er = some el := by
    simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
    obtain ⟨el, hel, rfl⟩ := h4; exact ⟨el, hel, rfl⟩
  have hxs2 := liftList_some h2
  have hcols2 := hcols
  rw [hcols', hcolsd] at hcols2
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols2 hxs2
  rw [hname', hname] at hnum
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  obtain ⟨hle, hIeq⟩ := interval_window hI
  have hW : winOf ws p' = winNat (EF.intervalToWindow iv) := by rw [hwin p' h1, hwin', hw0]
  subst hp'
  rintro i ds ⟨ev, hevD, he, ha⟩
  have hevO : ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i :=
    (hev i ev he).2 ((Logic.withObl_agree (fun o ho => he ▸ hxo o ho)).1 hevD)
  obtain ⟨v, hv, hwsat⟩ := (hrows i ds).1 ⟨ev, hevO, he, ha⟩
  rw [hW] at hwsat; unfold Mean.winF at hwsat; rw [dif_pos hle, ← hIeq] at hwsat
  obtain ⟨j, hji, hIj, haddj, hrmk⟩ := hwsat
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF haddj
  have hEa := loaded_ref_eholds href.2.1 (loaded_of_in hok0 hoksf hAg hR hin h3) hS hc
  have hT := triggerToClause_exact hC hσ hta hwfr hexr hφr w j hEa
  refine ⟨w, ?_, ?_⟩
  · rw [← hxs, ← hv]; exact List.map_congr_left hw
  refine (hsem _ i).2 w (fun z hz => switch_bound hbinds hT z (hzs z hz)) ?_
  refine ⟨j, hji, ?_, ?_, fun k h1k h2k => ?_⟩
  · rw [Logic.withObl_τ, hτA, ← hτ]; exact hIj
  · obtain ⟨β', hβ', hβs⟩ := (toF_true_iff (S := S) hN hrtok σA w j).2 hT
    rw [hβr, Option.some.injEq] at hβ'; subst hβ'
    exact (main_trigger_withObl hC hβr hresr hΓ hinj hinj' w j).2 hβs
  · have hL : T (S := S) N (lt.toFormula false) σA w k := by
      refine (toF_false_iff (S := S) hN hltok σA w k).2 fun hG => ?_
      by_contra hnf
      have hnφ : ¬ φl.sat σA w k := fun hs => hnf ⟨φl, hφl, hs⟩
      have hTn : THolds N σA w k { lt with filter := EF.simplifyNeg lt.filter } :=
        ⟨hG, φn, hφn, simplifyNeg_complete lt.filter hφn hφl hnφ⟩
      have hlw := trigger_letF_ref hC hσ htl hrr.1 (loaded_of_in hok0 hoksf hAg hR hinr hll) (hSr rm' hrm')
        (hbr el rfl) (table_hcols hoksf hAg href hcols hxs2) hTn
      have hlv := (Mean.sat_congr _ _ w v k fun y hy => hw y (Mean.fv_letF _ _ (hbr el rfl) hy)).1 hlw
      exact hrmk k h1k h2k hlv
    obtain ⟨β', hβ', hβs⟩ := hL
    rw [hβl, Option.some.injEq] at hβ'; subst hβ'
    exact (main_trigger_withObl hC hβl hresl hΓ hinj hinj' w k).2 hβs

/-- **A kept exact `once` table means its switch, minus direction.** -/
theorem kept_once_switch_minus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {x : String} {iv : Efc.Interval} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {body : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) (Enf.mkF (.once iv (t.toFormula true)))) = some body)
    (hzs : ∀ z ∈ zs, z ∈ (Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x))
    {d0 d' : EF.TableDef} (hta : EF.triggerToClause t = .ok d0.add) (hrm0 : d0.remove = none)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    (hbinds : EF.switchBinds args t = true) {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    (hw0 : d0.window = EF.intervalToWindow iv)
    (hcolsd : d0.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.table p cols add rm))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    (hwin : ∀ p', u32 p = some p' → winOf ws p' = winNat d'.window)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .minus (N.ev x) (args.map fun a => N.var a.1) body := by
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨φo, hφo⟩ := foldr_ex_some zs hb
  have hφo' := hφo
  simp only [Enf.mkF, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφo'
  obtain ⟨I, hI, β', hβ', hφeq⟩ := hφo'
  rw [hβ, Option.some.injEq] at hβ'; subst hβ'
  simp only [Option.some.injEq] at hφeq; subst hφeq
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) zs _ hφo
  rw [hb, Option.some.injEq] at hψ; subst hψ
  have hsame := href.1 d0.add d0.remove
  have hcols' : d'.columns = d0.columns := by have := congrArg EF.TableDef.columns hsame; simpa using this
  have hname' : d'.name = d0.name := by have := congrArg EF.TableDef.name hsame; simpa using this
  have hwin' : d'.window = d0.window := by have := congrArg EF.TableDef.window hsame; simpa using this
  obtain ⟨-, hnum, hcols, hin, -, -⟩ := hdef
  obtain ⟨p', xs, ea, er, h1, h2, h3, h4, hbd, -, hrows⟩ :=
    engine_table_rows S table hok hA hp hk stable hflow hm hρ hall hAr hd
  have hcols2 := hcols
  rw [hcols', hcolsd] at hcols2
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols2 (liftList_some h2)
  rw [hname', hname] at hnum
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  obtain ⟨hle, hIeq⟩ := interval_window hI
  have hW : winOf ws p' = winNat (EF.intervalToWindow iv) := by rw [hwin p' h1, hwin', hw0]
  subst hp'
  rintro i ds ⟨ev, hevD, he, ha⟩
  have hevO : ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i :=
    (hev i ev he).2 ((Logic.withObl_agree (fun o ho => he ▸ hxo o ho)).1 hevD)
  obtain ⟨v, hv, hwsat⟩ := (hrows i ds).1 ⟨ev, hevO, he, ha⟩
  rw [hW] at hwsat; unfold Mean.winF at hwsat; rw [dif_pos hle, ← hIeq] at hwsat
  obtain ⟨j, hji, hIj, haddj, -⟩ := hwsat
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF haddj
  have hEa := loaded_ref_eholds href.2.1 (loaded_of_in hok0 hoksf hAg hR hin h3) hS hc
  have hT := triggerToClause_exact hC hσ hta hwf hex hφf w j hEa
  refine ⟨w, ?_, ?_⟩
  · rw [← hxs, ← hv]; exact List.map_congr_left hw
  refine (hsem _ i).2 w (fun z hz => switch_bound hbinds hT z (hzs z hz)) ?_
  refine ⟨j, hji, ?_, ?_, fun _ _ _ => trivial⟩
  · rw [Logic.withObl_τ, hτA, ← hτ]; exact hIj
  · obtain ⟨β', hβ', hβs⟩ := (toF_true_iff (S := S) hN htok σA w j).2 hT
    rw [hβ, Option.some.injEq] at hβ'; subst hβ'
    exact (main_trigger_withObl hC hβ hres hΓ hinj hinj' w j).2 hβs

end EnfflashVerified
