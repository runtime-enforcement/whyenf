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

/-! ### The converse: the moved guards give back the lookups -/

theorem split_sat_rev {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ} :
    ∀ f : EF.FE, (∀ g ∈ Load.split f, (feF M g).sat σ v i) → (feF M f).sat σ v i
  | .and a b, h => ⟨split_sat_rev a fun g hg => h g (by simp [Load.split, hg]),
      split_sat_rev b fun g hg => h g (by simp [Load.split, hg])⟩
  | .bool _, h | .lookup .., h | .cmp .., h | .or .., h | .not _, h => h _ (by simp [Load.split])

theorem match_teTs (v : Val S.voc) :
    ∀ (ts : List EF.TE) (ds : List V), ts.all (fun | .app .. => false | _ => true) = true →
      List.Forall₂ (PAMatch M v) (ts.map fun | .var x => .var x | .lit c => .lit c | .app .. => .wild) ds →
      Term.evalList v (teTs (S := S) M ts) = some ds
  | [], [], _, _ => rfl
  | t :: ts, d :: ds, hex, .cons h hs => by
    simp only [List.all_cons, Bool.and_eq_true] at hex
    simp only [teTs, Term.evalList, match_teTs v ts ds hex.2 hs, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
    cases t with
    | var x => simp only [PAMatch] at h; simp [teT, Term.eval, h]
    | lit c => simp only [PAMatch] at h; simp [teT, Term.eval, h]
    | app _ _ => simp at hex

theorem movedOf_rev {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ} {pats : List (List EF.GP)}
    {params : List String} {part : EF.FE} {gp : EF.GP} (h : Load.movedOf pats params part = some gp)
    (hs : GPHolds M σ v i gp) : (feF M part).sat σ v i := by
  cases part with
  | lookup nm args =>
    simp only [Load.movedOf] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ev, hev, he, hm⟩ := hs
      simp only [Bool.and_eq_true] at hc
      exact ⟨ev.args, match_teTs M v args ev.args hc.2 hm, ev, hev, he, rfl⟩
    · cases h
  | _ => simp [Load.movedOf] at h

theorem moveStep_rev {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ} {params : List String} :
    ∀ (parts : List EF.FE) (acc : List (List EF.GP) × EF.FE),
      MoveInv M σ v i (parts.foldl (Load.moveStep params) acc) →
      MoveInv M σ v i acc ∧ ∀ g ∈ parts, (feF M g).sat σ v i
  | [], acc, h => ⟨h, fun _ h => by cases h⟩
  | part :: parts, acc, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨⟨⟨g, hg, hgs⟩, hf⟩, hparts⟩ := moveStep_rev parts _ h
    unfold Load.moveStep at hg hf
    cases hm : Load.movedOf acc.1 params part with
    | some gp =>
      rw [hm] at hg hf
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      have hgp := movedOf_rev M hm (hgs gp (List.mem_append.2 (.inr (.head _))))
      refine ⟨⟨⟨g0, hg0, fun p hp => hgs p (List.mem_append.2 (.inl hp))⟩, hf⟩, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hgp
      · exact hparts q hq
    | none =>
      rw [hm] at hg hf
      have : (feF M acc.2).sat σ v i ∧ (feF M part).sat σ v i := by
        simp only at hf
        split at hf
        · rename_i heq; rw [heq]; exact ⟨trivial, hf⟩
        · exact hf
      refine ⟨⟨⟨g, hg, hgs⟩, this.1⟩, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact this.2
      · exact hparts q hq

/-- **The clause with the binding lookups as guards implies the `.ef` clause.** -/
theorem guardFilterVariables_stronger {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ}
    {c : EF.EClause} (params : List String) (h : EHolds M σ v i (Load.guardFilterVariables c params)) :
    EHolds M σ v i c := by
  unfold Load.guardFilterVariables at h
  have hfold := moveStep_rev M (σ := σ) (v := v) (i := i) (params := params) (Load.split c.filter)
    (if c.patterns.isEmpty then [[]] else c.patterns, .bool true)
  have hlen : ∀ (parts : List EF.FE) (acc : List (List EF.GP) × EF.FE),
      (parts.foldl (Load.moveStep params) acc).1.length = acc.1.length := by
    intro parts
    induction parts with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons]; rw [ih]
      unfold Load.moveStep; split <;> simp
  generalize hr : List.foldl (Load.moveStep params) _ (Load.split c.filter) = r at h hfold
  have hrl := hlen (Load.split c.filter) (if c.patterns.isEmpty then [[]] else c.patterns, .bool true)
  rw [hr] at hrl
  obtain ⟨pats, filt⟩ := r
  obtain ⟨hg, hf⟩ := h
  have hne : pats ≠ [] := by
    intro e; subst e
    simp only [List.length_nil] at hrl
    split at hrl
    · simp at hrl
    · rename_i hn; exact hn (List.isEmpty_iff.2 (List.length_eq_zero_iff.1 hrl.symm))
  have hinv : MoveInv M σ v i (pats, filt) := by
    refine ⟨?_, hf⟩
    simp only at hg
    split at hg
    · rename_i hall
      obtain ⟨g, hg'⟩ := List.exists_mem_of_ne_nil pats hne
      refine ⟨g, hg', fun p hp => ?_⟩
      have := List.all_eq_true.1 hall g hg'
      rw [List.isEmpty_iff] at this; subst this; cases hp
    · rcases hg with hg | hg
      · exact absurd hg hne
      · exact hg
  obtain ⟨⟨⟨g, hg0, hgs⟩, _⟩, hparts⟩ := hfold hinv
  refine ⟨?_, split_sat_rev M c.filter hparts⟩
  split at hg0
  · rename_i he
    left; exact List.isEmpty_iff.1 he
  · right; exact ⟨g, hg0, hgs⟩

end EnfflashVerified
