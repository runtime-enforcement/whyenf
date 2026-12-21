/-
  C1, third step: the loader turns the lookups of a filter that give a value to a variable
  into guards (`Efc.Load.guardFilterVariables`). An `.ef` clause implies the clause it turns
  into: a lookup that holds is an event that matches the pattern it becomes.
-/
import Proof.Compiler.Clause
import Efc.Load

namespace EnfflashVerified
open Paper Efc

variable {V : Type} {S : EnfflashCore.Sem V} (M : EFNames V)

theorem teTs_match (v : Val S.voc) :
    ∀ (ts : List EF.TE) (ds : List V), Term.evalList v (teTs (S := S) M ts) = some ds →
      List.Forall₂ (PAMatch M v)
        (ts.map fun | .var x => .var x | .lit c => .lit c | .app .. => .wild) ds
  | [], ds, h => by simp only [teTs, Term.evalList, Option.some.injEq] at h; subst h; exact .nil
  | t :: ts, ds, h => by
    simp only [teTs, Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds', rfl⟩ := h
    refine .cons ?_ (teTs_match v ts ds' hds')
    cases t with
    | var x => simpa [PAMatch, teT, Term.eval] using hd
    | lit c => simp only [teT, Term.eval, Option.some.injEq] at hd; simp [PAMatch, hd]
    | app f us => simp [PAMatch]

theorem movedOf_holds {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ} {pats : List (List EF.GP)}
    {params : List String} {part : EF.FE} {gp : EF.GP} (h : Load.movedOf pats params part = some gp)
    (hs : (feF M part).sat σ v i) : GPHolds M σ v i gp := by
  cases part with
  | lookup nm args =>
    simp only [Load.movedOf] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      obtain ⟨ds, hds, ev, hev, he, ha⟩ := hs
      exact ⟨ev, hev, he, by rw [ha]; exact teTs_match M v args ds hds⟩
    · cases h
  | _ => simp [Load.movedOf] at h

theorem split_sat {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ} :
    ∀ f : EF.FE, (feF M f).sat σ v i → ∀ g ∈ Load.split f, (feF M g).sat σ v i
  | .and a b, h, g, hg => by
    simp only [Load.split, List.mem_append] at hg
    rcases hg with hg | hg
    · exact split_sat a h.1 g hg
    · exact split_sat b h.2 g hg
  | .bool _, h, g, hg | .lookup .., h, g, hg | .cmp .., h, g, hg | .or .., h, g, hg
  | .not _, h, g, hg => by
    simp only [Load.split, List.mem_singleton] at hg; subst hg; exact h

/-- What holds while the conjuncts of the filter are moved. -/
def MoveInv (σ : Str S.voc.toSignature) (v : Val S.voc) (i : ℕ) (acc : List (List EF.GP) × EF.FE) :
    Prop :=
  (∃ g ∈ acc.1, ∀ p ∈ g, GPHolds M σ v i p) ∧ (feF M acc.2).sat σ v i

theorem moveStep_inv {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ} {params : List String} :
    ∀ (parts : List EF.FE) (acc : List (List EF.GP) × EF.FE), (∀ g ∈ parts, (feF M g).sat σ v i) →
      MoveInv M σ v i acc → MoveInv M σ v i (parts.foldl (Load.moveStep params) acc)
  | [], acc, _, h => h
  | part :: parts, acc, hp, h => by
    simp only [List.foldl_cons]
    refine moveStep_inv parts _ (fun g hg => hp g (.tail _ hg)) ?_
    have hpart := hp part (.head _)
    obtain ⟨⟨g, hg, hgs⟩, hf⟩ := h
    unfold Load.moveStep
    split
    · rename_i gp hm
      refine ⟨⟨g ++ [gp], List.mem_map.2 ⟨g, hg, rfl⟩, fun p hp' => ?_⟩, hf⟩
      rcases List.mem_append.1 hp' with hp' | hp'
      · exact hgs p hp'
      · rw [List.mem_singleton.1 hp']; exact movedOf_holds M hm hpart
    · refine ⟨⟨g, hg, hgs⟩, ?_⟩
      split
      · exact hpart
      · exact ⟨hf, hpart⟩

/-- **An `.ef` clause implies the clause with its binding lookups as guards.** -/
theorem guardFilterVariables_weaker {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ}
    {c : EF.EClause} (params : List String) (h : EHolds M σ v i c) :
    EHolds M σ v i (Load.guardFilterVariables c params) := by
  obtain ⟨hg, hf⟩ := h
  have hinit : MoveInv M σ v i (if c.patterns.isEmpty then [[]] else c.patterns, .bool true) := by
    refine ⟨?_, trivial⟩
    split
    · exact ⟨[], .head _, fun _ h => by cases h⟩
    · rename_i hne
      rcases hg with hg | hg
      · rw [hg] at hne; simp at hne
      · exact hg
  have := moveStep_inv M (params := params) (Load.split c.filter) _ (split_sat M c.filter hf) hinit
  unfold Load.guardFilterVariables
  generalize List.foldl (Load.moveStep params) _ (Load.split c.filter) = r at this
  obtain ⟨pats, filt⟩ := r
  obtain ⟨⟨g, hg', hgs⟩, hf'⟩ := this
  refine ⟨?_, hf'⟩
  dsimp only
  split
  · left; rfl
  · right; exact ⟨g, hg', hgs⟩

end EnfflashVerified
