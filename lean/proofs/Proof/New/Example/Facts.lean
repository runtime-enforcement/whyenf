import Proof.New.Example.Computed
import Proof.New.Example.Tables
import Std.Data.String.ToInt
import Std.Data.String.ToNat
/-! The total functions that the kernel cannot run, from the equations. -/
namespace EnfflashVerified.New.Example
open Efc Efc.Enf

/-- An equation that the kernel can check by evaluation. -/
elab "by_eval" : tactic => Lean.Elab.Tactic.closeMainGoalUsing `by_eval fun t _ => do
  let some (_, a, _) := (← Lean.Meta.whnfR (← Lean.instantiateMVars t)).consumeMData.eq? | throwError "no equation"
  Lean.Meta.mkEqRefl a

theorem toInt_zero : "0".toInt? = some 0 := by
  exact Int.toInt?_repr 0

theorem sort2 (a b : String) (h : a ≤ b) : sortedStrings [a, b] = [a, b].eraseDups ∧ sortedStrings [b, a] = [a, b].eraseDups := by
  have p (l : List String) : (l.mergeSort fun a b => decide (a ≤ b)).Pairwise (fun a b => (decide (a ≤ b)) = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp_all; exact String.le_trans h1 h2)
      (fun a b => by simp; exact String.le_total a b) l
  have q : [a, b].Pairwise (fun a b => (decide (a ≤ b)) = true) := by simp [h]
  have e (l : List String) (hl : l.Perm [a, b]) : (l.mergeSort fun a b => decide (a ≤ b)) = [a, b] :=
    ((List.mergeSort_perm l _).trans hl).eq_of_pairwise
      (fun x y _ _ h1 h2 => String.le_antisymm (by simpa using h1) (by simpa using h2)) (p l) q
  exact ⟨by rw [sortedStrings, e _ (.refl _)], by rw [sortedStrings, e _ (.swap ..)]⟩

theorem cdg_eq (h : Computed) : EF.cdgEdges false tnf = [(0, 1), (1, 0)] := by
  have h0 : (Trigger.mk [] fE).predicates smap = ["A", "B"] := by
    rw [show (Trigger.mk [] fE).predicates smap = sortedStrings (predicates smap fE ++ []) from rfl, h.predicatesE_eq]
    exact (sort2 "A" "B" (by decide)).1
  have h1 : (Trigger.mk [[fS, fA]] fT).predicates smap = ["A", "Sup_Exists0"] := by
    rw [show (Trigger.mk [[fS, fA]] fT).predicates smap =
      sortedStrings (predicates smap fT ++ (predicates smap fS ++ (predicates smap fA ++ []))) from rfl,
      h.predicatesS_eq, h.predicatesA_eq, h.predicatesT_eq]
    exact (sort2 "A" "Sup_Exists0" (by decide)).2
  unfold EF.cdgEdges
  rw [show predMap tnf.letMap = smap from h.predMap_eq]
  simp only [tnf, supE, causeB, List.map_toArray, List.map_cons, List.map_nil, h0, h1]
  by_eval

theorem synthetic_eq (h : Computed) : EF.syntheticDecls decls [supE, causeB] = [⟨"Sup_Exists0", []⟩] := by
  have e : EF.syntheticDecls decls [supE, causeB] =
      ((EF.scanSynth register (EF.scanSynth register (EF.scanSynth register (EF.scanSynth register seen fE) fS) fA) fT).map
        fun (n, ts) => ({ name := n, types := ts } : EF.EventDecl)).mergeSort fun a b => decide (a.name ≤ b.name) := by
    by_eval
  rw [e, h.scanE_eq, h.scanS_eq, h.scanA_eq, h.scanT_eq]
  simp [seen]
end EnfflashVerified.New.Example
