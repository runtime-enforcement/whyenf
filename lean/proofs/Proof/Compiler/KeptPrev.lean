/-
  C3 for `prev` tables: a kept `prev` table, which the loader makes a lagged definition, means
  its switch (`●_I` of its trigger, closed) on `withObl σA Γ`, in the direction its obligation
  needs, as `once` tables do (`KeptTable.lean`). The window is the lagged definition's.
-/
import Proof.Compiler.KeptTable
import Proof.EngineLagged

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace

variable {V : Type} [Vals V]

/-- The window of a lagged definition is that of its table. -/
theorem lagWin_eq {a : ℕ} {b : Option ℕ} {a' : U64} {b' : Option U64} (h3 : u64? a = some a')
    (h4 : liftOpt u64? b = some b') {w : Option (Int × Option Int)}
    (hae : a = (w.getD (0, none)).1.toNat) (hbe : b = (w.getD (0, none)).2.map Int.toNat) :
    lagWin a' b' = winNat w := by
  have ha := u64_some h3
  cases w with
  | none =>
    simp only [Option.getD_none, Option.map_none] at hae hbe; subst hae hbe
    simp only [liftOpt] at h4; cases h4
    simp [lagWin, winNat, ha]
  | some w =>
    obtain ⟨x, y⟩ := w
    simp only [Option.getD_some] at hae hbe; subst hae hbe
    cases y with
    | none => simp only [Option.map_none, liftOpt] at h4; cases h4; simp [lagWin, winNat, ha]
    | some y =>
      simp only [Option.map_some, liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
      obtain ⟨b0, hb0, rfl⟩ := h4
      simp [lagWin, winNat, ha, u64_some hb0]

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **A kept `prev` table means its switch, plus direction**: where `∃z̄. ●_I φ` holds on
    `withObl σA Γ` (`φ` its trigger's formula), it has a row there. -/
theorem kept_prev_switch_plus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {x : String} {iv : Efc.Interval} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {body : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) (Enf.mkF (.prev iv (t.toFormula true)))) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ zs.map N.var)
    {d0 d' : EF.TableDef} (hta : EF.triggerToClause t = .ok d0.add)
    (hw0 : d0.window = EF.intervalToWindow iv)
    (hcolsd : d0.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {a : ℕ} {b : Option ℕ} {add : Efc.Core.Clause}
    (hd : Efc.Core.Def.lagged p cols a b add ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.lagged p cols a b add))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i)) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .plus (N.ev x) (args.map fun a => N.var a.1) body := by
  -- the formula: `∃z̄. ●_I β`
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
  obtain ⟨-, hnum, hcols, hin, -, hae, hbe⟩ := hdef
  obtain ⟨p', xs, a', b', ea, h1, h2, h3, h4, h5, hbd, hrows⟩ :=
    engine_lagged_rows S table hok hA hp hk stable hflow hm hρ hall hAr hd
  have hcols2 := hcols
  rw [hcols', hcolsd] at hcols2
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols2 (liftList_some h2)
  rw [hname', hname] at hnum
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  -- the window is the interval
  obtain ⟨hle, hIeq⟩ := interval_window hI
  have hW : lagWin a' b' = winNat (EF.intervalToWindow iv) := by
    rw [← hw0, ← hwin']; exact lagWin_eq h3 h4 hae hbe
  rintro i ds ⟨v, hv, hs⟩
  obtain ⟨v', hag, hos⟩ := (hsem _ i).1 v hs
  obtain ⟨hi0, hβj, hIj⟩ := hos
  have hβσ : β.sat σA v' (i - 1) := (main_trigger_withObl hC hβ hres hΓ hinj hinj' v' (i - 1)).1 hβj
  have hT := (toF_true_iff (S := S) hN htok σA v' (i - 1)).1 ⟨β, hβ, hβσ⟩
  have hIP : σP.τ i - σP.τ (i - 1) ∈ I := by
    have : (Logic.withObl σA Γ).τ = σP.τ := by rw [Logic.withObl_τ, hτA]
    rw [← this]; exact hIj
  have hprev := prev_def_means hC hσ hτ hta href hok0 hoksf hAg hR hcols hin h5 (liftList_some h2) hbd hS
    hi0 hIP hT
  have hv' : xs.val.map v' = ds.map some := by
    rw [hxs, ← hv]; exact List.map_congr_left fun y hy => hag y (hdisj y hy)
  obtain ⟨ev, hevO, he, ha⟩ := (hrows i ds).2 ⟨v', hv', by
    rw [hW]; unfold Mean.winF; rw [dif_pos hle, ← hIeq]; exact hprev⟩
  subst hp'
  exact ⟨ev, Logic.withObl_sub ((hev i ev he).1 hevO), he, ha⟩

/-- **A kept exact `prev` table means its switch, minus direction.** -/
theorem kept_prev_switch_minus (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {x : String} {iv : Efc.Interval} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {body : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) (Enf.mkF (.prev iv (t.toFormula true)))) = some body)
    (hzs : ∀ z ∈ zs, z ∈ (Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x))
    {d0 d' : EF.TableDef} (hta : EF.triggerToClause t = .ok d0.add)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    (hbinds : EF.switchBinds args t = true) {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    (hw0 : d0.window = EF.intervalToWindow iv)
    (hcolsd : d0.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {a : ℕ} {b : Option ℕ} {add : Efc.Core.Clause}
    (hd : Efc.Core.Def.lagged p cols a b add ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.lagged p cols a b add))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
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
  obtain ⟨-, hnum, hcols, hin, -, hae, hbe⟩ := hdef
  obtain ⟨p', xs, a', b', ea, h1, h2, h3, h4, h5, hbd, hrows⟩ :=
    engine_lagged_rows S table hok hA hp hk stable hflow hm hρ hall hAr hd
  have hcols2 := hcols
  rw [hcols', hcolsd] at hcols2
  have hxs : xs.val = args.map fun a => N.var a.1 := engine_cols hC hAg hcols2 (liftList_some h2)
  rw [hname', hname] at hnum
  have hp' : p' = N.ev x := engine_rel hC hAg hnum h1
  obtain ⟨hle, hIeq⟩ := interval_window hI
  have hW : lagWin a' b' = winNat (EF.intervalToWindow iv) := by
    rw [← hw0, ← hwin']; exact lagWin_eq h3 h4 hae hbe
  subst hp'
  rintro i ds ⟨ev, hevD, he, ha⟩
  have hevO : ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i :=
    (hev i ev he).2 ((Logic.withObl_agree (fun o ho => he ▸ hxo o ho)).1 hevD)
  obtain ⟨v, hv, hwsat⟩ := (hrows i ds).1 ⟨ev, hevO, he, ha⟩
  rw [hW] at hwsat; unfold Mean.winF at hwsat; rw [dif_pos hle, ← hIeq] at hwsat
  obtain ⟨hi0, haddj, hIj⟩ := hwsat
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF haddj
  have hEa := loaded_ref_eholds href.2.1 (loaded_of_in hok0 hoksf hAg hR hin h5) hS hc
  have hT := triggerToClause_exact hC hσ hta hwf hex hφf w (i - 1) hEa
  refine ⟨w, ?_, ?_⟩
  · rw [← hxs, ← hv]; exact List.map_congr_left hw
  refine (hsem _ i).2 w (fun z hz => switch_bound hbinds hT z (hzs z hz)) ?_
  refine ⟨hi0, ?_, ?_⟩
  · obtain ⟨β', hβ', hβs⟩ := (toF_true_iff (S := S) hN htok σA w (i - 1)).2 hT
    rw [hβ, Option.some.injEq] at hβ'; subst hβ'
    exact (main_trigger_withObl hC hβ hres hΓ hinj hinj' w (i - 1)).2 hβs
  · rw [Logic.withObl_τ, hτA, ← hτ]; exact hIj

end EnfflashVerified
