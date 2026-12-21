/-
  The meaning of a program's definitions as formulas, part 1: without time. An
  interpretation that is a time-point of a structure (`R p` = the rows of the `p`-events at
  `i`) gives filters, atoms, conjunctions of guards and clauses the meaning of their
  formulas (`filterF`, `atomF`, `conjF`, `clauseF`).
-/
import Proof.Values
import Spec.MFOTL

namespace EnfflashVerified.Mean
open Paper EnfflashCore

variable {Voc : Vocabulary}

/-! ### Formulas -/

def orF (φ ψ : UFormula Voc) : UFormula Voc := .neg (.and (.neg φ) (.neg ψ))

def gargTerm : GArg Voc → Term Voc
  | .var x => .var x
  | .val d => .const d

def atomF : Atom Voc → UFormula Voc
  | .pred p args => .pred p (args.map gargTerm)
  | .eq x c => .eq (.var x) c

def conjF : List (Atom Voc) → UFormula Voc
  | [] => .top
  | γ :: l => .and (atomF γ) (conjF l)

def disjF : List (UFormula Voc) → UFormula Voc
  | [] => .neg .top
  | φ :: l => orF φ (disjF l)

def filterF : Filter Voc → UFormula Voc
  | .tt => .top
  | .ff => .neg .top
  | .pred p ts => .pred p ts
  | .and φ ψ => .and (filterF φ) (filterF ψ)
  | .or φ ψ => orF (filterF φ) (filterF ψ)
  | .not φ => .neg (filterF φ)

/-- The rows of the `p`-events at `i`. -/
def rowsAt (S : Str Voc.toSignature) (i : ℕ) (p : Voc.ℰ) : Set (List Voc.𝔻) :=
  {r | ∃ ev ∈ S.D i, ev.e = p ∧ ev.args = r}

/-! ### Filters and atoms -/

theorem evalList_garg (v : Val Voc) :
    ∀ args : List (GArg Voc), Term.evalList v (args.map gargTerm) = args.mapM (GArg.eval v)
  | [] => rfl
  | a :: args => by
    cases a <;> simp [gargTerm, Term.evalList, Term.eval, GArg.eval, evalList_garg v args]

section
variable {S : Str Voc.toSignature} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

theorem filter_sat (v : Val Voc) : ∀ f : Filter Voc, f.holds R v ↔ (filterF f).sat S v i
  | .tt => by simp [Filter.holds, filterF, UFormula.sat]
  | .ff => by simp [Filter.holds, filterF, UFormula.sat]
  | .pred p ts => by
    simp only [Filter.holds, filterF, UFormula.sat, hR, rowsAt, Set.mem_setOf_eq]
  | .and φ ψ => by
    simp only [Filter.holds, filterF, UFormula.sat, filter_sat v φ, filter_sat v ψ]
  | .or φ ψ => by
    simp only [Filter.holds, filterF, orF, UFormula.sat, filter_sat v φ, filter_sat v ψ]
    tauto
  | .not φ => by
    simp only [Filter.holds, filterF, UFormula.sat, filter_sat v φ]

theorem atom_sem (v : Val Voc) : ∀ γ : Atom Voc, v ∈ γ.sem R ↔ v.dom = γ.vars ∧ (atomF γ).sat S v i
  | .pred p args => by
    simp only [Atom.sem, atomF, UFormula.sat, evalList_garg, hR, rowsAt, Set.mem_setOf_eq]
  | .eq x c => by
    simp only [Atom.sem, atomF, UFormula.sat, Term.eval, Set.mem_singleton_iff, Atom.vars]
    constructor
    · rintro rfl
      refine ⟨?_, by simp [Val.upd]⟩
      ext y
      by_cases h : y = x
      · subst h; simp [Val.dom, Val.upd]
      · simp [Val.dom, Val.upd, Val.empty, h]
    · rintro ⟨hd, hx⟩
      funext y
      by_cases h : y = x
      · subst h; simp [Val.upd, hx]
      · have : y ∉ v.dom := by rw [hd]; exact h
        simp only [Val.dom, Set.mem_setOf_eq, Option.not_isSome_iff_eq_none] at this
        simp [Val.upd, Function.update_of_ne h, Val.empty, this]

end

/-! ### Congruence -/

theorem garg_congr {v w : Val Voc} (a : GArg Voc) (h : ∀ x ∈ a.vars, v x = w x) :
    a.eval v = a.eval w := by
  cases a <;> simp_all [GArg.eval, GArg.vars]

theorem atom_congr {S : Str Voc.toSignature} {i : ℕ} {v w : Val Voc} (γ : Atom Voc)
    (h : ∀ x ∈ γ.vars, v x = w x) : (atomF γ).sat S v i ↔ (atomF γ).sat S w i := by
  cases γ with
  | pred p args =>
    simp only [atomF, UFormula.sat, evalList_garg]
    have : ∀ l : List (GArg Voc), (∀ a ∈ l, ∀ x ∈ a.vars, v x = w x) →
        l.mapM (GArg.eval v) = l.mapM (GArg.eval w) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro hl
        simp only [List.mapM_cons, garg_congr a (hl a List.mem_cons_self),
          ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
    rw [this args fun a ha x hx => h x ⟨a, ha, hx⟩]
  | eq x c =>
    simp only [atomF, UFormula.sat, Term.eval]
    rw [h x rfl]

/-! ### Conjunctions of guards -/

/-- The valuations with domain `X` that satisfy the atoms `L`. -/
def SemL (S : Str Voc.toSignature) (i : ℕ) (X : Set Voc.𝕍) (L : List (Atom Voc)) : Set (Val Voc) :=
  {v | v.dom = X ∧ ∀ γ ∈ L, (atomF γ).sat S v i}

section
variable {S : Str Voc.toSignature} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

theorem join_step {X : Set Voc.𝕍} {L : List (Atom Voc)} (hX : ∀ γ ∈ L, γ.vars ⊆ X) (γ : Atom Voc) :
    join (SemL S i X L) (γ.sem R) = SemL S i (X ∪ γ.vars) (L ++ [γ]) := by
  ext u
  constructor
  · rintro ⟨a, ⟨ha, hL⟩, b, hb, hab, rfl⟩
    rw [atom_sem hR] at hb
    obtain ⟨hbd, hbs⟩ := hb
    have hua : ∀ x ∈ X, a.union b x = a x := by
      intro x hx
      rw [← ha] at hx
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hx
      simp [Val.union, hy]
    have hub : ∀ x ∈ γ.vars, a.union b x = b x := by
      intro x hx
      rw [← hbd] at hx
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hx
      cases hax : a x with
      | none => simp [Val.union, hax]
      | some z => simp [Val.union, hax, hy, hab x z y hax hy]
    refine ⟨?_, fun γ' hγ' => ?_⟩
    · ext x
      simp only [Val.dom, Val.union, Set.mem_setOf_eq, Set.mem_union, ← ha, ← hbd]
      cases a x <;> simp
    · rcases List.mem_append.1 hγ' with hγ' | hγ'
      · exact (atom_congr γ' fun x hx => hua x (hX γ' hγ' hx)).2 (hL γ' hγ')
      · rw [List.mem_singleton] at hγ'
        subst hγ'
        exact (atom_congr _ fun x hx => hub x hx).2 hbs
  · rintro ⟨hu, hL⟩
    have hcov : ∀ x ∈ X ∪ γ.vars, (u x).isSome := fun x hx => by rw [← hu] at hx; exact hx
    refine ⟨u.restrict X, ⟨Val.restrict_dom fun x hx => hcov x (.inl hx), fun γ' hγ' => ?_⟩,
      u.restrict γ.vars, ?_, ?_, ?_⟩
    · exact (atom_congr γ' fun x hx => Val.restrict_agree u X x (hX γ' hγ' hx)).2
        (hL γ' (List.mem_append_left _ hγ'))
    · rw [atom_sem hR]
      exact ⟨Val.restrict_dom fun x hx => hcov x (.inr hx),
        (atom_congr γ fun x hx => Val.restrict_agree u _ x hx).2 (hL γ (by simp))⟩
    · intro x y z hy hz
      simp only [Val.restrict] at hy hz
      split at hy <;> split at hz <;> simp_all
    · funext x
      simp only [Val.union, Val.restrict]
      by_cases h1 : x ∈ X
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hcov x (.inl h1))
        simp [h1, hy]
      · by_cases h2 : x ∈ γ.vars
        · simp [h1, h2]
        · have : x ∉ u.dom := by rw [hu]; rintro (h | h) <;> contradiction
          simp only [Val.dom, Set.mem_setOf_eq, Option.not_isSome_iff_eq_none] at this
          simp [h1, h2, this]

theorem fold_sem : ∀ (l L : List (Atom Voc)) (X : Set Voc.𝕍), (∀ γ ∈ L, γ.vars ⊆ X) →
    l.foldl (fun A γ => join A (γ.sem R)) (SemL S i X L) =
      SemL S i (X ∪ {x | ∃ γ ∈ l, x ∈ γ.vars}) (L ++ l)
  | [], L, X, _ => by simp [SemL]
  | γ :: l, L, X, hX => by
    rw [List.foldl_cons, join_step hR hX γ, fold_sem l (L ++ [γ]) (X ∪ γ.vars) (by
      intro γ' hγ'
      rcases List.mem_append.1 hγ' with h | h
      · exact (hX γ' h).trans Set.subset_union_left
      · rw [List.mem_singleton] at h; subst h; exact Set.subset_union_right)]
    simp only [List.append_assoc, List.singleton_append]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons, exists_eq_or_imp]
    tauto

/-- **A conjunction of guards means its formula.** -/
theorem guard_sem (κ : EGuard Voc) (v : Val Voc) :
    v ∈ κ.sem R ↔ v.dom = Fin.guardVars κ ∧ ∀ γ ∈ κ.toList, (atomF γ).sat S v i := by
  have hhead : κ.head.sem R = SemL S i κ.head.vars [κ.head] := by
    ext w
    rw [atom_sem hR]
    simp [SemL]
  unfold EGuard.sem
  rw [hhead, fold_sem hR κ.tail [κ.head] _ (by simp)]
  simp only [SemL, Set.mem_setOf_eq, Fin.guardVars, NList.toList, List.singleton_append]
  apply and_congr_left'
  constructor <;> intro h <;> rw [h] <;> ext x <;>
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons, exists_eq_or_imp]

end

end EnfflashVerified.Mean
