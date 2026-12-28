/-
  The meaning of a program's definitions as formulas, part 1: without time. An
  interpretation that is a time-point of a structure (`R p` = the rows of the `p`-events at
  `i`) gives filters, atoms, conjunctions of guards and clauses the meaning of their
  formulas (`filterF`, `atomF`, `conjF`, `clauseF`). Clauses are about partial valuations `v`, formulas about total ones:
  `v.tot` is `v` where it has a value.
-/
import Proof.Values
import Paper.Proof.Eval
import Spec.MFOTL

namespace EnfflashVerified.Mean
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val
  EGuard EGuards GArg Label Formula Str NList evalList?)
open EnfflashCore

variable {V : Type} [Vals V]

variable {Voc : Vocabulary}

/-! ### Formulas -/

def orF (φ ψ : UFormula Voc) : UFormula Voc := .neg (.and (.neg φ) (.neg ψ))

def atomF : Atom Voc.toNames → UFormula Voc
  | .pred p args => .pred p (args.map GArg.term)
  | .eq x c => .eq (.var x) c

def conjF : List (Atom Voc.toNames) → UFormula Voc
  | [] => .top
  | γ :: l => .and (atomF γ) (conjF l)

def disjF : List (UFormula Voc) → UFormula Voc
  | [] => .neg .top
  | φ :: l => orF φ (disjF l)

def filterF : Filter Voc.toNames → UFormula Voc
  | .tt => .top
  | .ff => .neg .top
  | .pred p ts => .pred p ts
  | .eq t c => .eq t c
  | .and φ ψ => .and (filterF φ) (filterF ψ)
  | .or φ ψ => orF (filterF φ) (filterF ψ)
  | .not φ => .neg (filterF φ)

/-- The rows of the `p`-events at `i`. -/
def rowsAt (S : Str Voc) (i : ℕ) (p : Voc.ℰ) : Set (List Voc.𝔻) := {r | (p, r) ∈ S.D i}

def optF : Option (Filter Voc.toNames) → UFormula Voc
  | some f => filterF f
  | none => .top

def clauseF : Clause Voc.toNames → UFormula Voc
  | .guarded π φ => .and (disjF (π.toList.map fun κ => conjF κ.toList)) (optF φ)
  | .filter φ => filterF φ

/-! ### Free variables -/

theorem fv_atomF : ∀ γ : Atom Voc.toNames, (atomF γ).fv = γ.vars
  | .pred p args => by ext x; simp [atomF, Formula.fv, Atom.vars]
  | .eq x c => by simp [atomF, Formula.fv, Term.vars, Atom.vars]

theorem fv_conjF : ∀ L : List (Atom Voc.toNames), (conjF L).fv = {x | ∃ γ ∈ L, x ∈ γ.vars}
  | [] => by simp [conjF, Formula.fv]
  | γ :: L => by
    ext x
    simp only [conjF, Formula.fv, fv_atomF, fv_conjF L, Set.mem_union, Set.mem_setOf_eq,
      List.mem_cons, exists_eq_or_imp]

theorem fv_filterF : ∀ f : Filter Voc.toNames, (filterF f).fv = f.fv
  | .tt | .ff => by simp [filterF, Formula.fv, Filter.fv]
  | .pred p ts | .eq t c => by simp only [filterF, Formula.fv, Filter.fv]
  | .and φ ψ | .or φ ψ => by simp [filterF, orF, Formula.fv, Filter.fv, fv_filterF φ, fv_filterF ψ]
  | .not φ => by simp [filterF, Formula.fv, Filter.fv, fv_filterF φ]

theorem fv_disjF : ∀ l : List (UFormula Voc), (disjF l).fv = {x | ∃ φ ∈ l, x ∈ φ.fv}
  | [] => by simp [disjF, Formula.fv]
  | φ :: l => by
    ext x
    simp only [disjF, orF, Formula.fv, fv_disjF l, Set.mem_union, Set.mem_setOf_eq,
      List.mem_cons, exists_eq_or_imp]

/-- The variables of the optional filter of a clause with guards. -/
def optVars (φ : Option (Filter Voc.toNames)) : Set Voc.𝕍 := {x | ∃ f ∈ φ, x ∈ f.fv}

theorem fv_optF (φ : Option (Filter Voc.toNames)) : (optF φ).fv = optVars φ := by
  cases φ with
  | none => simp [optF, Formula.fv, optVars]
  | some f => simp [optF, fv_filterF, optVars]

/-! ### Filters, atoms, conjunctions of guards -/

section
variable {S : Str Voc} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

theorem filter_sat (v : Val Voc) : ∀ f : Filter Voc.toNames, f.fv ⊆ v.dom → (f.holds R v ↔ (filterF f).sat S v.tot i)
  | .tt, _ => by simp [Filter.holds, filterF, Formula.sat]
  | .ff, _ => by simp [Filter.holds, filterF, Formula.sat]
  | .pred p ts, h => Paper.pred_holds_iff (hR p) (by simpa only [Formula.fv, Filter.fv] using h)
  | .eq t c, h => by
    simp only [Filter.holds, filterF, Formula.sat]
    rw [Term.eval?_tot fun x hx => h hx, Option.some.injEq]
  | .and φ ψ, h => by
    simp only [Filter.holds, filterF, Formula.sat]
    rw [filter_sat v φ fun x hx => h (.inl hx), filter_sat v ψ fun x hx => h (.inr hx)]
  | .or φ ψ, h => by
    simp only [Filter.holds, filterF, orF, Formula.sat]
    rw [filter_sat v φ fun x hx => h (.inl hx), filter_sat v ψ fun x hx => h (.inr hx)]
    tauto
  | .not φ, h => by
    simp only [Filter.holds, filterF, Formula.sat]
    rw [filter_sat v φ h]

theorem opt_sat (v : Val Voc) (φ : Option (Filter Voc.toNames)) (h : optVars φ ⊆ v.dom) :
    (∀ f ∈ φ, f.holds R v) ↔ (optF φ).sat S v.tot i := by
  cases φ with
  | none => simp [optF, Formula.sat]
  | some f =>
    rw [optF, ← filter_sat hR v f fun x hx => h ⟨f, rfl, hx⟩]
    exact ⟨fun H => H f rfl, fun H f' hf' => by cases hf'; exact H⟩

theorem atom_sat (v : Val Voc) (γ : Atom Voc.toNames) (h : γ.vars ⊆ v.dom) : γ.holds R v ↔ (atomF γ).sat S v.tot i := by
  cases γ with
  | pred p args => exact Paper.pred_holds_iff (hR p) (by rw [← fv_atomF] at h; exact h)
  | eq x c =>
    have hx : (v x).isSome := h (show x ∈ ({x} : Set Voc.𝕍) from rfl)
    simp only [Atom.holds, atomF, Formula.sat, Term.eval]
    rw [Val.some_tot hx, Option.some.injEq]

end

theorem conjF_sat {S : Str Voc} {i : ℕ} {v : Voc.𝕍 → Voc.𝔻} :
    ∀ L : List (Atom Voc.toNames), (conjF L).sat S v i ↔ ∀ γ ∈ L, (atomF γ).sat S v i
  | [] => by simp [conjF, Formula.sat]
  | γ :: L => by simp [conjF, Formula.sat, conjF_sat L]

theorem disjF_sat {S : Str Voc} {i : ℕ} {v : Voc.𝕍 → Voc.𝔻} :
    ∀ l : List (UFormula Voc), (disjF l).sat S v i ↔ ∃ φ ∈ l, φ.sat S v i
  | [] => by simp [disjF, Formula.sat]
  | φ :: l => by
    simp only [disjF, orF, Formula.sat, disjF_sat l, List.mem_cons, exists_eq_or_imp]
    by_cases h : φ.sat S v i <;> simp [h]

/-! ### Clauses -/

/-- The clause binds the columns `xs` and the variables of its filter in each conjunction of
    guards; without guards, it has no variables, nor the let columns. -/
def Binds (c : Clause Voc.toNames) (xs : List Voc.𝕍) : Prop :=
  match c with
  | .guarded π φ => ∀ κ ∈ π.toList, {x | x ∈ xs} ⊆ Fin.guardVars κ ∧ ∀ f ∈ φ, f.fv ⊆ Fin.guardVars κ
  | .filter φ => φ.fv = ∅ ∧ xs = []

/-- Each conjunction of guards binds, with the parameters `xs`, the variables of the filter. -/
def FBinds (c : Clause Voc.toNames) (xs : List Voc.𝕍) : Prop :=
  match c with
  | .guarded π φ => ∀ κ ∈ π.toList, ∀ f ∈ φ, f.fv ⊆ {x | x ∈ xs} ∪ Fin.guardVars κ
  | .filter φ => φ.fv ⊆ {x | x ∈ xs}

theorem Binds.fbinds {c : Clause Voc.toNames} {xs : List Voc.𝕍} (h : Binds c xs) : FBinds c xs := by
  cases c with
  | guarded π φ => exact fun κ hκ f hf => ((h κ hκ).2 f hf).trans Set.subset_union_right
  | filter φ => show φ.fv ⊆ _; rw [h.1]; exact Set.empty_subset _

/-- The columns `xs` are among the variables of the clause and `X`. -/
def Has (c : Clause Voc.toNames) (X : Set Voc.𝕍) (xs : List Voc.𝕍) : Prop :=
  match c with
  | .guarded π φ => ∀ κ ∈ π.toList, ∀ x ∈ xs, x ∈ Fin.guardVars κ ∪ optVars φ ∪ X
  | .filter φ => ∀ x ∈ xs, x ∈ φ.fv ∪ X

section
variable {S : Str Voc} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

/-- **A clause means its formula**, for valuations with the domain that the semantics gives it. -/
theorem guarded_sem (π : EGuards Voc.toNames) (φ : Option (Filter Voc.toNames)) (X : Set Voc.𝕍) (v : Val Voc) :
    v ∈ (Clause.guarded π φ).sem R X ↔ ∃ κ ∈ π.toList, v.dom = Fin.guardVars κ ∪ optVars φ ∪ X ∧
      (conjF κ.toList).sat S v.tot i ∧ (optF φ).sat S v.tot i := by
  refine exists_congr fun κ => and_congr_right fun _ => and_congr_right fun hd => ?_
  have hd : v.dom = Fin.guardVars κ ∪ optVars φ ∪ X := hd
  rw [conjF_sat, opt_sat hR v φ (by rw [hd]; exact fun x hx => .inl (.inr hx))]
  refine and_congr_left' (forall_congr' fun γ => forall_congr' fun hγ => ?_)
  exact atom_sat hR v γ (by rw [hd]; exact fun x hx => .inl (.inl ⟨γ, hγ, hx⟩))

theorem filter_sem (φ : Filter Voc.toNames) (X : Set Voc.𝕍) (v : Val Voc) :
    v ∈ (Clause.filter φ).sem R X ↔ v.dom = φ.fv ∪ X ∧ (filterF φ).sat S v.tot i :=
  and_congr_right fun hd => filter_sat hR v φ (by rw [hd]; exact Set.subset_union_left)

/-- **The rows of a clause are the values of its columns where its formula holds.** -/
theorem rows_iff (c : Clause Voc.toNames) (X : Set Voc.𝕍) (xs : List Voc.𝕍) (hb : Has c X xs) (r : List Voc.𝔻) :
    r ∈ rows R c xs X ↔ ∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = r ∧ (clauseF c).sat S v i := by
  cases c with
  | guarded π φ =>
    constructor
    · rintro ⟨v, hv, hr⟩
      obtain ⟨κ, hκ, _, hc, hf⟩ := (guarded_sem hR π φ X v).1 hv
      refine ⟨v.tot, (Paper.mapM_tot.1 hr).2, ?_⟩
      simp only [clauseF, Formula.sat, disjF_sat]
      exact ⟨⟨_, List.mem_map_of_mem hκ, hc⟩, hf⟩
    · rintro ⟨w, hr, hs⟩
      simp only [clauseF, Formula.sat, disjF_sat] at hs
      obtain ⟨⟨_, hm, hc⟩, hf⟩ := hs
      obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hm
      set Y := Fin.guardVars κ ∪ optVars φ ∪ X with hY
      have ht : ∀ x ∈ Y, (Val.ofTot w Y).tot x = w x := fun x hx => Val.ofTot_tot hx
      refine ⟨Val.ofTot w Y, (guarded_sem hR π φ X _).2 ⟨κ, hκ, Val.ofTot_dom w Y, ?_, ?_⟩, Paper.mapM_tot.2 ⟨?_, ?_⟩⟩
      · exact (Formula.sat_congr _ S _ w i fun x hx => ht x (by rw [fv_conjF] at hx; exact .inl (.inl hx))).2 hc
      · exact (Formula.sat_congr _ S _ w i fun x hx => ht x (by rw [fv_optF] at hx; exact .inl (.inr hx))).2 hf
      · intro x hx; rw [Val.ofTot_dom]; exact hb κ hκ x hx
      · rw [← hr]; exact List.map_congr_left fun x hx => ht x (hb κ hκ x hx)
  | filter φ =>
    constructor
    · rintro ⟨v, hv, hr⟩
      exact ⟨v.tot, (Paper.mapM_tot.1 hr).2, ((filter_sem hR φ X v).1 hv).2⟩
    · rintro ⟨w, hr, hs⟩
      have ht : ∀ x ∈ φ.fv ∪ X, (Val.ofTot w (φ.fv ∪ X)).tot x = w x := fun x hx => Val.ofTot_tot hx
      refine ⟨Val.ofTot w (φ.fv ∪ X), (filter_sem hR φ X _).2 ⟨Val.ofTot_dom w _, ?_⟩, Paper.mapM_tot.2 ⟨?_, ?_⟩⟩
      · exact (Formula.sat_congr _ S _ w i fun x hx => ht x (by rw [fv_filterF] at hx; exact .inl hx)).2 hs
      · intro x hx; rw [Val.ofTot_dom]; exact hb x hx
      · rw [← hr]; exact List.map_congr_left fun x hx => ht x (hb x hx)

end

theorem Binds.has {c : Clause Voc.toNames} {xs : List Voc.𝕍} (h : Binds c xs) : Has c ∅ xs := by
  cases c with
  | guarded π φ => exact fun κ hκ x hx => .inl (.inl ((h κ hκ).1 hx))
  | filter φ => rw [h.2]; exact fun x hx => absurd hx List.not_mem_nil

theorem has_params (c : Clause Voc.toNames) (xs : List Voc.𝕍) : Has c {x | x ∈ xs} xs := by
  cases c with
  | guarded π φ => exact fun κ _ x hx => .inr hx
  | filter φ => exact fun x hx => .inr hx

/-! ### The meaning of a let -/

def exsF : List Voc.𝕍 → UFormula Voc → UFormula Voc
  | [], φ => φ
  | y :: ys, φ => .ex y (exsF ys φ)

theorem exsF_sat {S : Str Voc} {i : ℕ} (φ : UFormula Voc) :
    ∀ (ys : List Voc.𝕍) (v : Voc.𝕍 → Voc.𝔻), (exsF ys φ).sat S v i ↔
      ∃ w : Voc.𝕍 → Voc.𝔻, (∀ x, x ∉ ys → w x = v x) ∧ φ.sat S w i
  | [], v => by
    simp only [exsF]
    constructor
    · intro h; exact ⟨v, fun _ _ => rfl, h⟩
    · rintro ⟨w, hw, h⟩
      have : w = v := funext fun x => hw x List.not_mem_nil
      rwa [this] at h
  | y :: ys, v => by
    simp only [exsF, Formula.sat, exsF_sat φ ys]
    constructor
    · rintro ⟨d, w, hw, h⟩
      refine ⟨w, fun x hx => ?_, h⟩
      simp only [List.mem_cons, not_or] at hx
      rw [hw x hx.2, Function.update_of_ne hx.1]
    · rintro ⟨w, hw, h⟩
      refine ⟨w y, w, fun x hx => ?_, h⟩
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [hw x (by simp [hxy, hx]), Function.update_of_ne hxy]

theorem fv_exsF (φ : UFormula Voc) : ∀ ys : List Voc.𝕍, (exsF ys φ).fv = φ.fv \ {y | y ∈ ys}
  | [] => by simp [exsF]
  | y :: ys => by
    ext x
    simp only [exsF, Formula.fv, fv_exsF φ ys, Set.mem_diff, Set.mem_setOf_eq,
      Set.mem_singleton_iff, List.mem_cons]
    tauto

def atomVarsL : Atom Voc.toNames → List Voc.𝕍
  | .pred _ args => args.filterMap fun | .var x => some x | .val _ => none
  | .eq x _ => [x]

def guardVarsL (κ : EGuard Voc.toNames) : List Voc.𝕍 := κ.toList.flatMap atomVarsL

theorem atomVarsL_mem (γ : Atom Voc.toNames) (x : Voc.𝕍) : x ∈ atomVarsL γ ↔ x ∈ γ.vars := by
  cases γ with
  | pred p args =>
    simp only [atomVarsL, List.mem_filterMap, Atom.vars, Set.mem_setOf_eq]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    cases a with
    | var y => simp [GArg.term, Term.vars, eq_comm]
    | val c => simp [GArg.term, Term.vars]
  | eq y c => simp [atomVarsL, Atom.vars]

theorem guardVarsL_mem (κ : EGuard Voc.toNames) (x : Voc.𝕍) : x ∈ guardVarsL κ ↔ x ∈ Fin.guardVars κ := by
  simp only [guardVarsL, List.mem_flatMap, atomVarsL_mem, Fin.guardVars, Set.mem_setOf_eq]

open Classical in
/-- **The meaning of a let** with the columns `xs` and the clause `c`: for some conjunction
    of guards, its atoms and the filter hold, for some values of its other variables. -/
noncomputable def letF (c : Clause Voc.toNames) (xs : List Voc.𝕍) : UFormula Voc :=
  match c with
  | .guarded π φ => disjF (π.toList.map fun κ =>
      exsF ((guardVarsL κ).filter fun y => y ∉ xs) (.and (conjF κ.toList) (optF φ)))
  | .filter φ => filterF φ

open Classical in
/-- The meaning of a let holds if the formula of its clause does, for some values of the variables that are not columns. -/
theorem letF_sat {S : Str Voc} {i : ℕ} (c : Clause Voc.toNames) (xs : List Voc.𝕍) (hb : FBinds c xs)
    (v : Voc.𝕍 → Voc.𝔻) :
    (letF c xs).sat S v i ↔ ∃ w : Voc.𝕍 → Voc.𝔻, xs.map w = xs.map v ∧ (clauseF c).sat S w i := by
  cases c with
  | guarded π φ =>
    simp only [letF, clauseF, Formula.sat, disjF_sat, List.mem_map]
    constructor
    · rintro ⟨_, ⟨κ, hκ, rfl⟩, h⟩
      obtain ⟨w, hw, h⟩ := (exsF_sat _ _ v).1 h
      simp only [Formula.sat] at h
      refine ⟨w, List.map_congr_left fun x hx => hw x fun hm => ?_, ⟨_, ⟨κ, hκ, rfl⟩, h.1⟩, h.2⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hm
      exact hm.2 hx
    · rintro ⟨w, hw, ⟨_, ⟨κ, hκ, rfl⟩, hc⟩, hf⟩
      refine ⟨_, ⟨κ, hκ, rfl⟩, (exsF_sat _ _ v).2 ?_⟩
      set ys := (guardVarsL κ).filter fun y => y ∉ xs with hys
      let u : Voc.𝕍 → Voc.𝔻 := fun x => if x ∈ ys then w x else v x
      have hu : ∀ x ∈ {x | x ∈ xs} ∪ Fin.guardVars κ, u x = w x := by
        intro x hx
        by_cases h1 : x ∈ ys
        · exact if_pos h1
        · have hxs : x ∈ xs := by
            by_contra h2
            exact h1 (List.mem_filter.2 ⟨(guardVarsL_mem κ x).2 (hx.resolve_left h2), by simpa using h2⟩)
          exact (if_neg h1).trans (List.map_inj_left.1 hw x hxs).symm
      refine ⟨u, fun x hx => if_neg hx, ?_⟩
      simp only [Formula.sat]
      constructor
      · exact (Formula.sat_congr _ S _ w i fun x hx => hu x (by rw [fv_conjF] at hx; exact .inr hx)).2 hc
      · refine (Formula.sat_congr _ S _ w i fun x hx => hu x ?_).2 hf
        rw [fv_optF] at hx
        obtain ⟨f, hf', hx⟩ := hx
        exact hb κ hκ f hf' hx
  | filter φ =>
    simp only [letF, clauseF]
    constructor
    · intro h; exact ⟨v, rfl, h⟩
    · rintro ⟨w, hw, h⟩
      refine (Formula.sat_congr _ S _ w i fun x hx => ?_).2 h
      rw [fv_filterF] at hx
      exact (List.map_inj_left.1 hw x (hb hx)).symm

section
variable {S : Str Voc} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

theorem rows_letF (c : Clause Voc.toNames) (X : Set Voc.𝕍) (xs : List Voc.𝕍) (hh : Has c X xs) (hb : FBinds c xs)
    (r : List Voc.𝔻) : r ∈ rows R c xs X ↔ ∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = r ∧ (letF c xs).sat S v i := by
  rw [rows_iff hR c X xs hh r]
  constructor
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, (letF_sat c xs hb v).2 ⟨v, rfl, h⟩⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw, h⟩ := (letF_sat c xs hb v).1 h
    exact ⟨w, hw.trans hv, h⟩

/-- **The rows of a let are the values of its columns where its meaning holds.** -/
theorem let_rows (c : Clause Voc.toNames) (xs : List Voc.𝕍) (hb : Binds c xs) (r : List Voc.𝔻) :
    r ∈ rows R c xs ↔ ∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = r ∧ (letF c xs).sat S v i :=
  rows_letF hR c ∅ xs hb.has hb.fbinds r

/-- **The rows of a filter let are the values of its parameters where its meaning holds.** -/
theorem filter_let_rows (c : Clause Voc.toNames) (xs : List Voc.𝕍) (hb : FBinds c xs) (r : List Voc.𝔻) :
    r ∈ rows R c xs {x | x ∈ xs} ↔ ∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = r ∧ (letF c xs).sat S v i :=
  rows_letF hR c _ xs (has_params c xs) hb r

end

/-- **The meaning of a filter let has no other free variable than its parameters.** -/
theorem fv_letF_filter (c : Clause Voc.toNames) (xs : List Voc.𝕍) (hb : FBinds c xs) :
    (letF c xs).fv ⊆ {x | x ∈ xs} := by
  cases c with
  | guarded π φ =>
    intro x hx
    simp only [letF, fv_disjF, List.mem_map, Set.mem_setOf_eq] at hx
    obtain ⟨_, ⟨κ, hκ, rfl⟩, hx⟩ := hx
    rw [fv_exsF] at hx
    obtain ⟨hx, hn⟩ := hx
    simp only [Formula.fv, fv_conjF, fv_optF, Set.mem_union] at hx
    by_contra hxs
    have hg : x ∈ Fin.guardVars κ := by
      rcases hx with hx | ⟨f, hf, hx⟩
      · exact hx
      · exact (hb κ hκ f hf hx).resolve_left hxs
    exact hn (List.mem_filter.2 ⟨(guardVarsL_mem κ x).2 hg, by simpa using hxs⟩)
  | filter φ =>
    simp only [letF, fv_filterF]; exact hb

/-- **The meaning of a let has no other free variable than its columns.** -/
theorem fv_letF (c : Clause Voc.toNames) (xs : List Voc.𝕍) (hb : Binds c xs) : (letF c xs).fv ⊆ {x | x ∈ xs} :=
  fv_letF_filter c xs hb.fbinds

/-! ### Aggregations -/

/-- Each conjunction of guards binds exactly the variables `V`, and the filter reads no other;
    without guards, `V` is the variables of the filter. -/
def ABinds (c : Clause Voc.toNames) (V : Set Voc.𝕍) : Prop :=
  match c with
  | .guarded π φ => ∀ κ ∈ π.toList, Fin.guardVars κ = V ∧ ∀ f ∈ φ, f.fv ⊆ V
  | .filter φ => φ.fv = V

theorem head_mem {α : Type} (π : NList α) : π.head ∈ π.toList := by
  simp [NList.toList]

theorem fv_clauseF (c : Clause Voc.toNames) (V : Set Voc.𝕍) (hb : ABinds c V) : (clauseF c).fv = V := by
  cases c with
  | filter φ => simp only [clauseF, fv_filterF]; exact hb
  | guarded π φ =>
    ext x
    simp only [clauseF, Formula.fv, fv_disjF, fv_optF, List.mem_map, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨_, ⟨κ, hκ, rfl⟩, hx⟩ | ⟨f, hf, hx⟩)
      · rw [fv_conjF] at hx; rw [← (hb κ hκ).1]; exact hx
      · exact (hb π.head (head_mem π)).2 f hf hx
    · intro hx
      refine .inl ⟨_, ⟨π.head, head_mem π, rfl⟩, ?_⟩
      rw [fv_conjF]
      have := (hb π.head (head_mem π)).1
      rw [← this] at hx; exact hx

section
variable {S : Str Voc} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

theorem clause_sem_iff (c : Clause Voc.toNames) (V : Set Voc.𝕍) (hb : ABinds c V) (v : Val Voc) :
    v ∈ c.sem R ∅ ↔ v.dom = V ∧ (clauseF c).sat S v.tot i := by
  cases c with
  | filter φ =>
    have hb' : φ.fv = V := hb
    rw [filter_sem hR, Set.union_empty, hb']; rfl
  | guarded π φ =>
    have hd : ∀ κ ∈ π.toList, Fin.guardVars κ ∪ optVars φ ∪ ∅ = V := by
      intro κ hκ
      rw [Set.union_empty, (hb κ hκ).1]
      exact Set.union_eq_left.2 fun x ⟨f, hf, hx⟩ => (hb κ hκ).2 f hf hx
    rw [guarded_sem hR]
    simp only [clauseF, Formula.sat, disjF_sat, List.mem_map]
    constructor
    · rintro ⟨κ, hκ, h, hc, hf⟩
      exact ⟨h.trans (hd κ hκ), ⟨_, ⟨κ, hκ, rfl⟩, hc⟩, hf⟩
    · rintro ⟨h, ⟨_, ⟨κ, hκ, rfl⟩, hc⟩, hf⟩
      exact ⟨κ, hκ, h.trans (hd κ hκ).symm, hc, hf⟩

end

/-- An aggregation over a clause that means `φ` means the aggregation over `φ` (`Paper.agg_eval`, with group variables that
    may be repeated). -/
theorem agg_eval (S : Str Voc) (j : ℕ) (R : Interpretation Voc) (T : Tables Voc)
    (τ : ℕ) (φ : UFormula Voc) (ys gs : List Voc.𝕍) (ω : Voc.Ω) (ss : List (Term Voc.toNames))
    (c : Clause Voc.toNames) (ℓ : Option Label) (p : Voc.ℰ) (cols : List (Col Voc.toNames))
    (hc : c.sem R ∅ = {v | v.dom = φ.fv ∧ φ.sat S v.tot j}) (hcols : cols.map Col.var = gs ++ ys)
    (hndy : ys.Nodup) (hng : ∀ y ∈ ys, y ∉ gs) (hlen : ∀ M, ∀ w ∈ Voc.ωhat ω ys.length M, w.length = ys.length)
    (row : List Voc.𝔻) : row ∈ Eval (.agg ℓ p cols ω ss gs ys c) R T τ ↔
      ∃ v : Voc.𝕍 → Voc.𝔻, (gs ++ ys).map v = row ∧ (Formula.agg ys ω ss gs φ : UFormula Voc).sat S v j := by
  classical
  simp only [Eval, hc, hcols, Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, ⟨hud, hus⟩, fin, M, hM, w, hw, hrow⟩
    rw [Paper.mapM_eq_some] at hrow
    set f : Voc.𝕍 → Option Voc.𝔻 := fun x => if x ∈ gs then u x else (ys.zip w).lookup x with hf
    set v : Voc.𝕍 → Voc.𝔻 := fun x => (f x).getD (Classical.arbitrary _) with hv
    have hfv : ∀ x ∈ gs ++ ys, f x = some (v x) := fun x hx => by
      have : f x ∈ row.map some := hrow ▸ List.mem_map_of_mem hx
      obtain ⟨a, -, ha⟩ := List.mem_map.1 this
      simp only [hv, ← ha, Option.getD_some]
    have huv : ∀ x ∈ gs, u x = some (v x) := fun x hx => by
      rw [← hfv x (List.mem_append_left _ hx)]; exact (if_pos hx).symm
    have hgs : ∀ x ∈ gs, x ∈ φ.fv := fun x hx => by
      rw [← hud]; show (u x).isSome; rw [huv x hx]; rfl
    have hysv : ys.map v = w := by
      refine List.map_injective_iff.2 (Option.some_injective _) ?_
      rw [← Paper.lookup_zip hndy (hlen M w hw), List.map_map]
      refine List.map_congr_left fun y hy => ?_
      exact (hfv y (List.mem_append_right _ hy)).symm.trans (if_neg (hng y hy))
    have hu : u ∈ fin.toFinset.val := by
      rw [Finset.mem_val, Set.Finite.mem_toFinset]; exact ⟨⟨hud, hus⟩, rfl⟩
    have hss : ∀ t ∈ ss, t.vars Voc ⊆ φ.fv := by
      have : evalList? u ss ∈ M.map some := hM ▸ Multiset.mem_map_of_mem (fun v => evalList? v ss) hu
      obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 this
      rw [← hud]; exact (Paper.evalList?_some hr.symm).1
    obtain ⟨himg, hinj⟩ := Paper.group_image (S := S) (j := j) hgs huv _ rfl
    have hMe : M = fin.toFinset.val.map fun v' => ss.map (Term.eval Voc v'.tot) := by
      refine Multiset.map_injective (Option.some_injective _) ?_
      rw [hM, Multiset.map_map]
      refine Multiset.map_congr rfl fun v' hv' => ?_
      rw [Finset.mem_val, Set.Finite.mem_toFinset] at hv'
      exact Draft.evalList?_tot fun x ⟨t, ht, hx⟩ => show x ∈ v'.dom from hv'.1.1 ▸ hss t ht hx
    refine ⟨v, ?_, ?_⟩
    · refine List.map_injective_iff.2 (Option.some_injective _) ?_
      rw [← hrow, List.map_map]
      exact List.map_congr_left fun x hx => (hfv x hx).symm
    · simp only [Formula.sat]
      have hBf : {v' | φ.sat S v' j ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ.fv, v' x = v x}.Finite :=
        himg ▸ fin.image _
      refine ⟨hgs, hss, himg ▸ ⟨_, u, ⟨⟨hud, hus⟩, rfl⟩, rfl⟩, hBf, ?_⟩
      rw [Paper.group_rows hss himg hinj fin hBf, ← hMe, hysv]
      exact hw
  · rintro ⟨v, hv, hs⟩
    simp only [Formula.sat] at hs
    obtain ⟨hgs, hss, ⟨u₀, hu₀, hu₁, hu₂⟩, hBf, hmem⟩ := hs
    set u := Val.ofTot u₀ φ.fv with hu
    have hud : u.dom = φ.fv := Val.ofTot_dom _ _
    have hus : φ.sat S u.tot j := (Formula.sat_congr φ S _ u₀ j fun x hx => Val.ofTot_tot hx).2 hu₀
    have huv : ∀ x ∈ gs, u x = some (v x) := fun x hx => by
      rw [hu, Val.ofTot_of_mem (hgs x hx), hu₁ x hx]
    obtain ⟨himg, hinj⟩ := Paper.group_image (S := S) (j := j) hgs huv _ rfl
    have fin : {v' : Val Voc | (v'.dom = φ.fv ∧ φ.sat S v'.tot j) ∧ gs.map v' = gs.map u}.Finite :=
      Set.Finite.of_finite_image (himg ▸ hBf) hinj
    refine ⟨u, ⟨hud, hus⟩, fin, _, ?_, ys.map v, Paper.group_rows hss himg hinj fin hBf ▸ hmem, ?_⟩
    · rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun v' hv' => ?_
      rw [Finset.mem_val, Set.Finite.mem_toFinset] at hv'
      exact (Draft.evalList?_tot fun x ⟨t, ht, hx⟩ => show x ∈ v'.dom from hv'.1.1 ▸ hss t ht hx).symm
    · rw [Paper.mapM_eq_some, ← hv, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      by_cases hg : x ∈ gs
      · rw [if_pos hg]; exact huv x hg
      · rw [if_neg hg]
        have hy : x ∈ ys := (List.mem_append.1 hx).resolve_left hg
        have h := Paper.lookup_zip hndy (w := ys.map v) (by simp)
        rw [List.map_map] at h
        exact List.map_inj_left.1 h x hy

section
variable {S : Str Voc} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

/-- **The rows of an aggregation are the values of its groups and results `ys` where its
    formula holds.** -/
theorem agg_rows {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {g : Voc.Ω}
    {ss : List (Term Voc.toNames)} {gs ys : List Voc.𝕍} {c : Clause Voc.toNames} (V : Set Voc.𝕍) (hb : ABinds c V)
    (hcols : cols.map Col.var = gs ++ ys) (hyn : ys.Nodup) (hdis : ∀ y ∈ ys, y ∉ gs)
    (hlen : ∀ M, ∀ w ∈ Voc.ωhat g ys.length M, w.length = ys.length)
    (T : Tables Voc) (τ : ℕ) (row : List Voc.𝔻) :
    row ∈ Eval (.agg ℓ p cols g ss gs ys c) R T τ ↔
      ∃ v : Voc.𝕍 → Voc.𝔻, (gs ++ ys).map v = row ∧ (Formula.agg ys g ss gs (clauseF c) : UFormula Voc).sat S v i :=
  agg_eval S i R T τ (clauseF c) ys gs g ss c ℓ p cols
    (Set.ext fun v => by rw [clause_sem_iff hR c V hb v, fv_clauseF c V hb]; rfl) hcols hyn hdis hlen row

end

end EnfflashVerified.Mean
