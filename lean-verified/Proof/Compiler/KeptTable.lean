/-
  C3 for tables: a kept `once` table means its switch (`◆_I` of its trigger, closed) on
  `withObl σA Γ`, in the direction its obligation needs (`kept_once_switch_plus`).

  The engine's window of the table is taken as a hypothesis (`hwin`): that the loader gives the
  engine the table's window (`winNat`), which is the interval of its formula (`interval_window`).
-/
import Proof.Compiler.KeptLet
import Proof.Compiler.Window

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace

/-- A formula closed by `∃` has a translation only if its body has one. -/
theorem foldr_ex_some {N : Names Efc.TVar V} {S : Sem V} :
    ∀ (zs : List Efc.TVar) {f : Enf.TF} {ψ : UFormula S.voc},
      formula N (zs.foldr (fun x f => Enf.mkF (.exists x f)) f) = some ψ → ∃ φ, formula (S := S) N f = some φ
  | [], f, ψ, h => ⟨ψ, h⟩
  | z :: zs, f, ψ, h => by
    simp only [List.foldr_cons, Enf.mkF, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨φ, hφ, -⟩ := h
    exact foldr_ex_some zs hφ

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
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
    (hΓ : ∀ o ∈ Γ, ∃ x, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a x, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a x, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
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
  obtain ⟨p', xs, ea, er, h1, h2, h3, h4, hbd, hrows⟩ :=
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

end EnfflashVerified
