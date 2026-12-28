/-
  `exDelay`, part E: a row of the loaded held table, added at `j'`, comes from the held let's
  trigger at `j'` under a valuation whose parameters are the row (without `_held`), and a
  marked row ends with the value of `j'` (`held_tab_row`).
-/
import Proof.Compiler.ExDelayB
import Proof.Compiler.Assembly
import Proof.Compiler.HeldSem

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

theorem cols_eq {sf : Load.St} (hAg : Agree M sf) :
    ∀ {names : List String} {cols : List Nat}, ColsIs sf names cols → ∀ {xs : List Aeneas.Std.U32},
      List.Forall₂ (fun k y => u32 k = some y) cols xs → xs = names.map M.var
  | [], [], .nil, _, .nil => rfl
  | q :: qs, k :: ks, .cons hq hqs, _ :: _, .cons hy hys => by
    rw [List.map_cons, cols_eq hAg hqs hys]
    congr 1
    exact Option.some.inj (hy.symm.trans (hAg.var q k hq))

theorem evalList_of_map {w : (S.voc.𝕍 → S.voc.𝔻)} {ys : List S.voc.𝕍} {ds : List S.voc.𝔻} (h : ys.map w = ds) :
    (ys.map (fun y => (Draft.Term.var y : Draft.Term S.voc.toNames))).map (Draft.Term.eval S.voc w) = ds := by
  subst h; rw [List.map_map]
  exact List.map_congr_left fun y _ => by simp [Draft.Term.eval]

theorem tholds_ts {σ : Draft.Str S.voc} {w : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} {t : Enf.Trigger}
    (h : THolds N σ w i t) : TS (S := S) N t σ w i := by
  obtain ⟨hg, hf⟩ := h
  refine ⟨?_, hf⟩
  rcases hg with hg | ⟨g, hg, hall⟩
  · exact .inl hg
  · exact .inr ⟨g, hg, hall⟩

/-- **A row of the loaded held table comes from the held let's trigger.** -/
theorem held_tab_row (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {tr : Enf.Trigger} {d0 d' : EF.TableDef} {n0 n0' : ℕ}
    (hex : (EF.exactTriggerToClause tr).run n0 = .ok (d0.add, n0'))
    (hwf : EF.filterWeaker false tr.filter = true) {φ : UFormula S.voc} (hφ : formula N tr.filter = some φ)
    (mk : Bool) (href : ItemRef M σA (.table (if mk then EF.markHeld d0 else d0)) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {add₀ : Core.Clause} (hin : LoadedIn s0 sf d'.add [] add₀) {ea : enfflash_core.eval.Clause V}
    (hla : liftClause add₀ = some ea) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    {cols : List Nat} (hcols : ColsIs sf (d'.columns.map (·.1)) cols) {xs : List Aeneas.Std.U32}
    (hxs : List.Forall₂ (fun k y => u32 k = some y) cols xs)
    {args : List (Efc.TVar × Option Efc.Ty)} (hcol0 : d0.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)))
    (htpA : ∀ i ev, ev.1 = M.rel "_tp" → (ev ∈ σA.D i ↔ ev ∈ σP.D i))
    (htpP : ∀ i r, r ∈ Mean.rowsAt σP i (M.rel "_tp") → r ∈ Mean.rowsAt σC i (M.rel "_tp"))
    {tpv : ℕ → V} (htp : ∀ k, ∀ r ∈ Mean.rowsAt σC k (M.rel "_tp"), r = [tpv k])
    {v' : (S.voc.𝕍 → S.voc.𝔻)} {j' : ℕ} {dsf : List S.voc.𝔻} (hv' : xs.map v' = dsf)
    (hs : (Mean.letF (clauseBack S ea) xs).sat σC v' j') :
    ∃ w, TS (S := S) N tr σA w j' ∧ ∃ ds, dsf = ds ++ (if mk then [tpv j'] else []) ∧
      (terms N ((args.map (·.1)).map Enf.dummyVar)).map (Draft.Term.eval S.voc w) = ds := by
  have hxs' := cols_eq hAg hcols hxs
  rw [table_cols_eq href] at hxs'
  have hL := loaded_of_in hok0 hoksf hAg hR hin hla
  -- the parameters, as variables
  have hpar : ((args.map fun a => (EF.san a.1.1, a.2.getD a.1.2)).map (fun x => x.1)).map M.var =
      args.map fun a => N.var a.1 := by
    simp only [List.map_map, Function.comp_def, hC.var]
  have hdum : terms (S := S) N ((args.map (·.1)).map Enf.dummyVar) =
      (args.map fun a => N.var a.1).map Draft.Term.var := by
    rw [terms_dummy]; simp only [List.map_map, Function.comp_def]
  -- split the row into the parameters and the rest
  have split : ∀ (B : List Aeneas.Std.U32), xs = (args.map fun a => N.var a.1) ++ B → ∀ w : (S.voc.𝕍 → S.voc.𝔻),
      (∀ x ∈ xs, w x = v' x) → ∃ ds rest, dsf = ds ++ rest ∧ B.map v' = rest ∧
        (terms N ((args.map (·.1)).map Enf.dummyVar)).map (Draft.Term.eval S.voc w) = ds := by
    intro B hB w hw
    rw [hB, List.map_append] at hv'
    refine ⟨_, _, hv'.symm, rfl, ?_⟩
    rw [hdum]
    refine evalList_of_map ?_
    rw [List.map_inj_left]
    intro x hx
    exact hw x (by rw [hB]; exact List.mem_append_left _ hx)
  cases mk with
  | false =>
    simp only [Bool.false_eq_true, if_false] at href hxs' ⊢
    obtain ⟨w, hw, hT⟩ := held_row_ref hC hσ hex hwf hφ false (by simpa using href.2.1) hL hS hs
    rw [hcol0, hpar] at hxs'
    obtain ⟨ds, rest, hd, hB, he⟩ := split [] (by rw [hxs', List.append_nil]) w hw
    simp only [List.map_nil] at hB
    cases rest with
    | nil => exact ⟨w, tholds_ts hT, ds, hd, he⟩
    | cons _ _ => simp at hB
  | true =>
    simp only [if_true] at href hxs' ⊢
    obtain ⟨w, hw, hT, hg⟩ := held_row_tp hC hσ hex hwf hφ href.2.1 hL hS hs
    simp only [EF.markHeld, List.map_append, hcol0, hpar, List.map_cons, List.map_nil] at hxs'
    obtain ⟨ds, rest, hd, hB, he⟩ := split _ hxs' w hw
    refine ⟨w, tholds_ts hT, ds, ?_, he⟩
    -- `_held` is the value of `j'`
    obtain ⟨ev, hev, hev1, hf⟩ := hg
    have hP := (htpA j' ev hev1).1 hev
    have hr := htp j' ev.2 (htpP j' ev.2 (by rw [← hev1]; exact hP))
    rw [hr] at hf
    simp only [EF.outTp, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hf
    have hwv := hw (M.var "_held") (by rw [hxs']; simp)
    rw [hf] at hwv
    simp only [List.map_cons, List.map_nil] at hB
    cases rest with
    | nil => simp at hB
    | cons d rest' =>
      simp only [List.map_cons, List.cons.injEq] at hB
      obtain ⟨h1, h2⟩ := hB
      rw [← hwv] at h1
      cases rest' with
      | nil => rw [hd, h1]
      | cons _ _ => simp at h2

end EnfflashVerified
