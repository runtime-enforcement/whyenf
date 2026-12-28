/-
  **A `.now` let that compression drops means its switch** (`dropped_now_switch_means`): its rows
  on `σA` are those of its clause (`RowsIn`/`RowsOut`, which `c2_global` gives), and its clause
  is the snow clause of its trigger (`snowTriggerToClause_weaker`, and `_exact` for the minus
  direction). The same as `kept_now_switch_means`, without the engine.
-/
import Proof.Compiler.KeptLet

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof EnfflashCore

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

theorem f2_of_map {α : Type} {f : α → S.voc.𝕍} {v : (S.voc.𝕍 → S.voc.𝔻)} :
    ∀ (xs : List α) (r : List S.voc.𝔻), xs.map (fun a => v (f a)) = r →
      List.Forall₂ (fun a d => v (f a) = d) xs r
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: xs, d :: r, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (f2_of_map xs r h.2)

theorem map_of_f2 {α : Type} {f : α → S.voc.𝕍} {v : (S.voc.𝕍 → S.voc.𝔻)} :
    ∀ {xs : List α} {r : List S.voc.𝔻}, List.Forall₂ (fun a d => v (f a) = d) xs r →
      xs.map (fun a => v (f a)) = r
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by simp only [List.map_cons, h, map_of_f2 hs]

theorem dropped_now_switch_means (hN : DomOk N) (hC : Compat M N) {σA : Draft.Str S.voc}
    (hσ : CmpOk M N σA) {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {x : String} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {body : UFormula S.voc}
    (hb : formula N (((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (t.toFormula true)) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    {ex : Bool} {n n' : ℕ} {d0 : EF.LetDef}
    (hsn : (snowC sg letMap ex t).run n = .ok (d0.clause, n'))
    (hB : n' ≤ B) (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hpar : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) (hname : d0.name = EF.san x)
    (hin : ∀ i, RowsIn M σA i d0) (hout : ∀ i, RowsOut M σA i d0)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) (sgn : Sign)
    (hexact : sgn = .minus → EF.filterWeaker false t.filter = true ∧
      (t.guards.all (·.all EF.exactGuard) = true ∨ ex = true) ∧ EF.switchBinds args t = true)
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) body := by
  have hrel : M.rel d0.name = N.ev x := by rw [hname, hC.rel]
  have hps : d0.params.map (·.1) = args.map (fun a => EF.san a.1.1) := by
    rw [hpar, List.map_map]; rfl
  cases sgn with
  | plus =>
    refine let_means_plus S (OSt := σA) (hrow := ?_) (switch_body_trigger hN hC hΓ hinj hinj' htok hres hb hdisj)
      (fun i ev he h => h)
    intro v i hT r hv
    obtain ⟨v1, hv1, hE⟩ := snowC_weaker hC hσ hF hsn hB v i hT
    obtain ⟨ev, hev, he, ha⟩ := hin i r ⟨v1, hE, by
      rw [hps, List.forall₂_map_left_iff]
      refine (f2_of_map (f := fun a => N.var a.1) (v := v1) args r ?_).imp fun a d h => by
        simp only at h ⊢; rw [hC.var]; exact h
      rw [← hv, List.map_map]
      refine List.map_congr_left fun a ha => ?_
      simp only [Function.comp_apply]
      exact hv1 a.1 (apart_of_check (List.all_eq_true.1 hpa a ha))⟩
    refine ⟨ev, hev, he.trans hrel, ha⟩
    -- the parameters' numbers
  | minus =>
    obtain ⟨hwf, hex, hbinds⟩ := hexact rfl
    intro i ds hevD
    have hevσ : ((N.ev x, ds) : Draft.REv S.voc) ∈ σA.D i := (Logic.withObl_agree (fun o ho => hxo o ho)).1 hevD
    obtain ⟨w, hE, hf2⟩ := hout i _ hevσ hrel.symm
    have hT := snowC_exact hC hσ hsn hwf hex hφf w i hE
    refine ⟨w, ?_, switch_trigger_body hN hC hΓ hinj hinj' htok hres hb w i hT⟩
    rw [hps, List.forall₂_map_left_iff] at hf2
    have hf2' : List.Forall₂ (fun a d => w (N.var a.1) = d) args ds :=
      hf2.imp fun (a : Efc.TVar × Option Efc.Ty) d h => by simp only at h ⊢; rw [← hC.var]; exact h
    rw [List.map_map]
    exact map_of_f2 (f := fun (a : Efc.TVar × Option Efc.Ty) => N.var a.1) hf2'

end EnfflashVerified
