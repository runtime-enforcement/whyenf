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

end EnfflashVerified.Mean
