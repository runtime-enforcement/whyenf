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

variable {V : Type} [Vals V]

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

/-! ### Clauses -/

def optF : Option (Filter Voc) → UFormula Voc
  | some f => filterF f
  | none => .top

def clauseF : Clause Voc → UFormula Voc
  | .guarded π φ => .and (disjF (π.toList.map fun κ => conjF κ.toList)) (optF φ)
  | .filter φ => filterF φ

theorem filter_congr {S : Str Voc.toSignature} {i : ℕ} {v w : Val Voc} :
    ∀ f : Filter Voc, (∀ x ∈ f.fv, v x = w x) → ((filterF f).sat S v i ↔ (filterF f).sat S w i)
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .pred p ts, h => by
    simp only [filterF, UFormula.sat]
    rw [Term.evalList_congr v w ts h]
  | .and φ ψ, h | .or φ ψ, h => by
    simp only [filterF, orF, UFormula.sat]
    rw [filter_congr φ fun x hx => h x (.inl hx), filter_congr ψ fun x hx => h x (.inr hx)]
  | .not φ, h => by
    simp only [filterF, UFormula.sat]
    rw [filter_congr φ h]

theorem atom_covers {S : Str Voc.toSignature} {i : ℕ} {v : Val Voc} :
    ∀ γ : Atom Voc, (atomF γ).sat S v i → v.Covers γ.vars
  | .pred p args, h => by
    simp only [atomF, UFormula.sat, evalList_garg] at h
    obtain ⟨ds, hds, _⟩ := h
    rintro x ⟨a, ha, hx⟩
    obtain ⟨d, _, hd⟩ := EnfflashVerified.forall₂_mem_left (EnfflashVerified.mapM_some hds) ha
    cases a with
    | val => cases hx
    | var y =>
      cases hx
      simp only [GArg.eval] at hd
      rw [hd]; rfl
  | .eq x c, h => by
    simp only [atomF, UFormula.sat, Term.eval] at h
    intro y hy; cases hy; rw [h]; rfl

theorem conjF_sat {S : Str Voc.toSignature} {i : ℕ} {v : Val Voc} :
    ∀ L : List (Atom Voc), (conjF L).sat S v i ↔ ∀ γ ∈ L, (atomF γ).sat S v i
  | [] => by simp [conjF, UFormula.sat]
  | γ :: L => by simp [conjF, UFormula.sat, conjF_sat L]

theorem disjF_sat {S : Str Voc.toSignature} {i : ℕ} {v : Val Voc} :
    ∀ l : List (UFormula Voc), (disjF l).sat S v i ↔ ∃ φ ∈ l, φ.sat S v i
  | [] => by simp [disjF, UFormula.sat]
  | φ :: l => by
    simp only [disjF, orF, UFormula.sat, disjF_sat l, List.mem_cons, exists_eq_or_imp]
    by_cases h : φ.sat S v i <;> simp [h]

theorem proj_congr {v w : Val Voc} : ∀ xs : List Voc.𝕍, (∀ x ∈ xs, v x = w x) → v.proj xs = w.proj xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [Val.proj, List.mapM_cons] at *
    rw [h x List.mem_cons_self]
    have := proj_congr xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [Val.proj] at this
    rw [this]

/-- The clause binds the columns `xs` and the variables of its filter in each conjunction of
    guards; without guards, it has no variables, nor the let columns. -/
def Binds (c : Clause Voc) (xs : List Voc.𝕍) : Prop :=
  match c with
  | .guarded π φ => ∀ κ ∈ π.toList, {x | x ∈ xs} ⊆ Fin.guardVars κ ∧ ∀ f ∈ φ, f.fv ⊆ Fin.guardVars κ
  | .filter φ => φ.fv = ∅ ∧ xs = []

section
variable {S : Str Voc.toSignature} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

/-- **The rows of a clause are the values of its columns where its formula holds.** -/
theorem clause_rows (c : Clause Voc) (xs : List Voc.𝕍) (hb : Binds c xs) (r : List Voc.𝔻) :
    r ∈ rows R c xs ↔ ∃ u : Val Voc, u.proj xs = some r ∧ (clauseF c).sat S u i := by
  cases c with
  | guarded π φ =>
    have hopt : ∀ v, (∀ f ∈ φ, f.holds R v) ↔ (optF φ).sat S v i := by
      intro v; cases φ with
      | none => simp [optF, UFormula.sat]
      | some f => simp [optF, filter_sat hR]
    constructor
    · rintro ⟨v, ⟨⟨κ, hκ, hvκ⟩, hf⟩, hproj⟩
      refine ⟨v, hproj, ?_, (hopt v).1 hf⟩
      rw [disjF_sat]
      exact ⟨_, List.mem_map_of_mem hκ, (conjF_sat _).2 ((guard_sem hR κ v).1 hvκ).2⟩
    · rintro ⟨u, hproj, hdisj, hf⟩
      rw [disjF_sat] at hdisj
      obtain ⟨_, hm, hc⟩ := hdisj
      obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hm
      rw [conjF_sat] at hc
      obtain ⟨hxs, hfv⟩ := hb κ hκ
      have hcov : u.Covers (Fin.guardVars κ) := by
        rintro x ⟨γ, hγ, hx⟩; exact atom_covers γ (hc γ hγ) x hx
      set v := u.restrict (Fin.guardVars κ)
      have hagree : ∀ x ∈ Fin.guardVars κ, v x = u x := Val.restrict_agree u _
      refine ⟨v, ⟨⟨κ, hκ, (guard_sem hR κ v).2 ⟨Val.restrict_dom hcov, fun γ hγ =>
        (atom_congr γ fun x hx => hagree x ⟨γ, hγ, hx⟩).2 (hc γ hγ)⟩⟩, ?_⟩, ?_⟩
      · rw [hopt]
        cases φ with
        | none => trivial
        | some f =>
          simp only [optF] at hf ⊢
          exact (filter_congr f fun x hx => hagree x (hfv f rfl hx)).2 hf
      · rw [proj_congr xs fun x hx => hagree x (hxs hx)]; exact hproj
  | filter φ =>
    obtain ⟨hfv, rfl⟩ := hb
    constructor
    · rintro ⟨v, ⟨_, hh⟩, hproj⟩
      exact ⟨v, hproj, (filter_sat hR v φ).1 hh⟩
    · rintro ⟨u, hproj, hs⟩
      refine ⟨Val.empty, ⟨?_, (filter_sat hR _ φ).2 ((filter_congr φ (by simp [hfv])).2 hs)⟩, hproj⟩
      rw [hfv]; ext x; simp [Val.dom, Val.empty]

end

/-! ### The meaning of a let -/

def exsF : List Voc.𝕍 → UFormula Voc → UFormula Voc
  | [], φ => φ
  | y :: ys, φ => .ex y (exsF ys φ)

theorem exsF_sat {S : Str Voc.toSignature} {i : ℕ} (φ : UFormula Voc) :
    ∀ (ys : List Voc.𝕍) (v : Val Voc), (exsF ys φ).sat S v i ↔
      ∃ w : Val Voc, (∀ x, x ∉ ys → w x = v x) ∧ (∀ y ∈ ys, (w y).isSome) ∧ φ.sat S w i
  | [], v => by
    simp only [exsF]
    constructor
    · intro h; exact ⟨v, fun _ _ => rfl, fun y hy => absurd hy List.not_mem_nil, h⟩
    · rintro ⟨w, hw, _, h⟩
      have : w = v := funext fun x => hw x List.not_mem_nil
      rwa [this] at h
  | y :: ys, v => by
    simp only [exsF, UFormula.sat, exsF_sat φ ys]
    constructor
    · rintro ⟨d, w, hw, hc, h⟩
      refine ⟨w, fun x hx => ?_, fun z hz => ?_, h⟩
      · simp only [List.mem_cons, not_or] at hx
        rw [hw x hx.2]; simp [Val.upd, Function.update_of_ne hx.1]
      · rcases List.mem_cons.1 hz with rfl | hz
        · by_cases hy : z ∈ ys
          · exact hc z hy
          · rw [hw z hy]; simp [Val.upd]
        · exact hc z hz
    · rintro ⟨w, hw, hc, h⟩
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hc y List.mem_cons_self)
      refine ⟨d, w, fun x hx => ?_, fun z hz => hc z (List.mem_cons_of_mem _ hz), h⟩
      by_cases hxy : x = y
      · subst hxy; simp [Val.upd, hd]
      · rw [hw x (by simp [hxy, hx])]; simp [Val.upd, Function.update_of_ne hxy]

def atomVarsL : Atom Voc → List Voc.𝕍
  | .pred _ args => args.filterMap fun | .var x => some x | .val _ => none
  | .eq x _ => [x]

def guardVarsL (κ : EGuard Voc) : List Voc.𝕍 := κ.toList.flatMap atomVarsL

theorem atomVarsL_mem (γ : Atom Voc) (x : Voc.𝕍) : x ∈ atomVarsL γ ↔ x ∈ γ.vars := by
  cases γ with
  | pred p args =>
    simp only [atomVarsL, List.mem_filterMap, Atom.vars, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, ha, h⟩
      cases a with
      | var y => cases h; exact ⟨_, ha, rfl⟩
      | val => cases h
    · rintro ⟨a, ha, hx⟩
      cases a with
      | var y => cases hx; exact ⟨_, ha, rfl⟩
      | val => cases hx
  | eq y c => simp [atomVarsL, Atom.vars]

theorem guardVarsL_mem (κ : EGuard Voc) (x : Voc.𝕍) : x ∈ guardVarsL κ ↔ x ∈ Fin.guardVars κ := by
  simp only [guardVarsL, List.mem_flatMap, atomVarsL_mem, Fin.guardVars, Set.mem_setOf_eq]

open Classical in
/-- **The meaning of a let** with the columns `xs` and the clause `c`: for some conjunction
    of guards, its atoms and the filter hold, for some values of its other variables. -/
noncomputable def letF (c : Clause Voc) (xs : List Voc.𝕍) : UFormula Voc :=
  match c with
  | .guarded π φ => disjF (π.toList.map fun κ =>
      exsF ((guardVarsL κ).filter fun y => y ∉ xs) (.and (conjF κ.toList) (optF φ)))
  | .filter φ => filterF φ

theorem proj_iff {v : Val Voc} {xs : List Voc.𝕍} {r : List Voc.𝔻} :
    v.proj xs = some r ↔ xs.map v = r.map some := by
  induction xs generalizing r with
  | nil => cases r <;> simp [Val.proj]
  | cons x xs ih =>
    simp only [Val.proj] at ih ⊢
    rw [List.mapM_cons]
    cases r with
    | nil =>
      simp only [List.map_cons, List.map_nil, reduceCtorEq, iff_false]
      cases v x <;> cases xs.mapM v <;> simp
    | cons d r =>
      simp only [List.map_cons, List.cons.injEq, ← ih]
      cases v x <;> cases xs.mapM v <;> simp

section
variable {S : Str Voc.toSignature} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

/-- **The rows of a let are the values of its columns where its meaning holds.** -/
theorem let_rows (c : Clause Voc) (xs : List Voc.𝕍) (hb : Binds c xs) (r : List Voc.𝔻) :
    r ∈ rows R c xs ↔ ∃ v : Val Voc, xs.map v = r.map some ∧ (letF c xs).sat S v i := by
  rw [clause_rows hR c xs hb r]
  cases c with
  | guarded π φ =>
    simp only [clauseF, letF, UFormula.sat, disjF_sat, List.mem_map]
    constructor
    · rintro ⟨u, hproj, ⟨_, ⟨κ, hκ, rfl⟩, hc⟩, hf⟩
      refine ⟨u, proj_iff.1 hproj, _, ⟨κ, hκ, rfl⟩, (exsF_sat _ _ u).2 ⟨u, fun _ _ => rfl, fun y hy => ?_, ?_, hf⟩⟩
      · have hy' := (List.mem_filter.1 hy).1
        rw [guardVarsL_mem] at hy'
        obtain ⟨γ, hγ, hx⟩ := hy'
        exact atom_covers γ ((conjF_sat _).1 hc γ hγ) y hx
      · exact hc
    · rintro ⟨v, hv, _, ⟨κ, hκ, rfl⟩, h⟩
      obtain ⟨w, hw, _, hc, hf⟩ := (exsF_sat _ _ v).1 h
      refine ⟨w, ?_, ⟨_, ⟨κ, hκ, rfl⟩, hc⟩, hf⟩
      rw [proj_iff, ← hv]
      refine List.map_congr_left fun x hx => hw x fun hm => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hm
      exact hm.2 hx
  | filter φ =>
    obtain ⟨_, rfl⟩ := hb
    simp only [clauseF, letF]
    constructor
    · rintro ⟨u, hproj, h⟩; exact ⟨u, proj_iff.1 hproj, h⟩
    · rintro ⟨v, hv, h⟩; exact ⟨v, proj_iff.2 hv, h⟩

end

/-! ### Free variables -/

theorem fv_atomF : ∀ γ : Atom Voc, (atomF γ).fv = γ.vars
  | .pred p args => by
    simp only [atomF, UFormula.fv, Atom.vars]
    induction args with
    | nil => simp [Term.varsList]
    | cons a args ih =>
      ext x
      simp only [List.map_cons, Term.varsList, Set.mem_union, ih, Set.mem_setOf_eq, List.mem_cons,
        exists_eq_or_imp]
      cases a <;> simp [gargTerm, Term.vars, GArg.vars]
  | .eq x c => by simp [atomF, UFormula.fv, Term.vars, Atom.vars]

theorem fv_conjF : ∀ L : List (Atom Voc), (conjF L).fv = {x | ∃ γ ∈ L, x ∈ γ.vars}
  | [] => by simp [conjF, UFormula.fv]
  | γ :: L => by
    ext x
    simp only [conjF, UFormula.fv, fv_atomF, fv_conjF L, Set.mem_union, Set.mem_setOf_eq,
      List.mem_cons, exists_eq_or_imp]

theorem fv_filterF : ∀ f : Filter Voc, (filterF f).fv = f.fv
  | .tt | .ff => by simp [filterF, UFormula.fv, Filter.fv]
  | .pred p ts => rfl
  | .and φ ψ | .or φ ψ => by simp [filterF, orF, UFormula.fv, Filter.fv, fv_filterF φ, fv_filterF ψ]
  | .not φ => by simp [filterF, UFormula.fv, Filter.fv, fv_filterF φ]

theorem fv_disjF : ∀ l : List (UFormula Voc), (disjF l).fv = {x | ∃ φ ∈ l, x ∈ φ.fv}
  | [] => by simp [disjF, UFormula.fv]
  | φ :: l => by
    ext x
    simp only [disjF, orF, UFormula.fv, fv_disjF l, Set.mem_union, Set.mem_setOf_eq,
      List.mem_cons, exists_eq_or_imp]

theorem fv_exsF (φ : UFormula Voc) : ∀ ys : List Voc.𝕍, (exsF ys φ).fv = φ.fv \ {y | y ∈ ys}
  | [] => by simp [exsF]
  | y :: ys => by
    ext x
    simp only [exsF, UFormula.fv, fv_exsF φ ys, Set.mem_diff, Set.mem_setOf_eq,
      Set.mem_singleton_iff, List.mem_cons]
    tauto

/-- **The meaning of a let has no other free variable than its columns.** -/
theorem fv_letF (c : Clause Voc) (xs : List Voc.𝕍) (hb : Binds c xs) : (letF c xs).fv ⊆ {x | x ∈ xs} := by
  cases c with
  | guarded π φ =>
    intro x hx
    simp only [letF, fv_disjF, List.mem_map, Set.mem_setOf_eq] at hx
    obtain ⟨_, ⟨κ, hκ, rfl⟩, hx⟩ := hx
    rw [fv_exsF] at hx
    obtain ⟨hx, hn⟩ := hx
    simp only [UFormula.fv, fv_conjF, Set.mem_union] at hx
    have hg : x ∈ Fin.guardVars κ := by
      rcases hx with hx | hx
      · exact hx
      · cases φ with
        | none => simp [optF, UFormula.fv] at hx
        | some f =>
          simp only [optF, fv_filterF] at hx
          exact (hb κ hκ).2 f rfl hx
    by_contra hxs
    exact hn (List.mem_filter.2 ⟨(guardVarsL_mem κ x).2 hg, by simpa using hxs⟩)
  | filter φ =>
    obtain ⟨hfv, rfl⟩ := hb
    simp [letF, fv_filterF, hfv]

/-! ### Filter lets -/

/-- Each conjunction of guards binds, with the parameters `xs`, the variables of the filter. -/
def FBinds (c : Clause Voc) (xs : List Voc.𝕍) : Prop :=
  match c with
  | .guarded π φ => ∀ κ ∈ π.toList, ∀ f ∈ φ, f.fv ⊆ {x | x ∈ xs} ∪ Fin.guardVars κ
  | .filter φ => φ.fv ⊆ {x | x ∈ xs}

theorem map_some_isSome {v : Val Voc} {xs : List Voc.𝕍} {r : List Voc.𝔻} (h : xs.map v = r.map some) :
    ∀ x ∈ xs, (v x).isSome := by
  intro x hx
  have : v x ∈ r.map some := h ▸ List.mem_map_of_mem hx
  obtain ⟨d, _, hd⟩ := List.mem_map.1 this
  rw [← hd]; rfl

section
variable {S : Str Voc.toSignature} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

/-- **The rows of a filter let are the values of its parameters where its meaning holds.** -/
theorem filter_let_rows (c : Clause Voc) (xs : List Voc.𝕍) (hb : FBinds c xs) (r : List Voc.𝔻) :
    r ∈ filterRows R c xs ↔ ∃ v : Val Voc, xs.map v = r.map some ∧ (letF c xs).sat S v i := by
  cases c with
  | guarded π φ =>
    have hopt : ∀ v, (∀ f ∈ φ, f.holds R v) ↔ (optF φ).sat S v i := by
      intro v; cases φ with
      | none => simp [optF, UFormula.sat]
      | some f => simp [optF, filter_sat hR]
    simp only [filterRows, Set.mem_setOf_eq, satFrom, letF, disjF_sat, List.mem_map]
    constructor
    · rintro ⟨E, ⟨hmap, hdom⟩, κ, hκ, u, ⟨E', hE', w, hw, hcw, rfl⟩, hf⟩
      rw [Set.mem_singleton_iff] at hE'
      subst hE'
      obtain ⟨hwd, hws⟩ := (guard_sem hR κ w).1 hw
      have hEs := map_some_isSome hmap
      have huw : ∀ x ∈ Fin.guardVars κ, E'.union w x = w x := by
        intro x hx
        cases hEx : E' x with
        | none => simp [Val.union, hEx]
        | some a =>
          have : (w x).isSome := by rw [← hwd] at hx; exact hx
          obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 this
          simp [Val.union, hEx, hb', hcw x a b hEx hb']
      refine ⟨E'.union w, ?_, _, ⟨κ, hκ, rfl⟩, (exsF_sat _ _ _).2 ⟨E'.union w, fun _ _ => rfl,
        fun y hy => ?_, ?_, (hopt _).1 hf⟩⟩
      · rw [← hmap]
        refine List.map_congr_left fun x hx => ?_
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hEs x hx)
        simp [Val.union, ha]
      · have hy' := (guardVarsL_mem κ y).1 (List.mem_filter.1 hy).1
        rw [huw y hy']
        rw [← hwd] at hy'; exact hy'
      · rw [conjF_sat]
        intro γ hγ
        exact (atom_congr γ fun x hx => huw x ⟨γ, hγ, hx⟩).2 (hws γ hγ)
    · rintro ⟨v, hv, _, ⟨κ, hκ, rfl⟩, h⟩
      obtain ⟨w', hw', hcw', hc, hf⟩ := (exsF_sat _ _ v).1 h
      rw [conjF_sat] at hc
      have hcov : w'.Covers (Fin.guardVars κ) := by
        rintro x ⟨γ, hγ, hx⟩; exact atom_covers γ (hc γ hγ) x hx
      have hxs : ∀ x ∈ xs, w' x = v x := fun x hx => hw' x fun hm => by
        simp only [List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 hx
      set E := v.restrict {x | x ∈ xs}
      set w := w'.restrict (Fin.guardVars κ)
      have hEw : ∀ x a b, E x = some a → w x = some b → a = b := by
        intro x a b ha hb'
        simp only [E, w, Val.restrict] at ha hb'
        split at ha <;> split at hb' <;> simp_all
      have hu : ∀ x ∈ {x | x ∈ xs} ∪ Fin.guardVars κ, E.union w x = w' x := by
        intro x hx
        by_cases h1 : x ∈ xs
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (map_some_isSome hv x h1)
          have hEx : E x = v x := by simp [E, Val.restrict, h1]
          simp only [Val.union]
          rw [hEx, ha, hxs x h1, ha]; rfl
        · have h2 : x ∈ Fin.guardVars κ := hx.resolve_left h1
          simp [E, w, Val.union, Val.restrict, h1, h2]
      have hwsem : w ∈ κ.sem R := (guard_sem hR κ w).2 ⟨Val.restrict_dom hcov, fun γ hγ =>
          (atom_congr γ fun x hx => Val.restrict_agree w' (Fin.guardVars κ) x ⟨γ, hγ, hx⟩).2 (hc γ hγ)⟩
      have hj : E.union w ∈ join {E} (κ.sem R) := by
        simp only [join, Set.mem_setOf_eq, Set.mem_singleton_iff, exists_eq_left]
        exact ⟨w, hwsem, hEw, rfl⟩
      refine ⟨E, ⟨?_, fun x hx => ?_⟩, κ, hκ, E.union w, hj, ?_⟩
      · rw [← hv]; exact List.map_congr_left fun x hx => by simp [E, Val.restrict, hx]
      · simp only [E, Val.restrict] at hx; split at hx
        · assumption
        · exact absurd rfl hx
      · rw [hopt]
        cases φ with
        | none => trivial
        | some f =>
          simp only [optF] at hf ⊢
          exact (filter_congr f fun x hx => hu x (hb κ hκ f rfl hx)).2 hf
  | filter φ =>
    simp only [filterRows, Set.mem_setOf_eq, satFrom, letF]
    constructor
    · rintro ⟨E, ⟨hmap, _⟩, h⟩
      exact ⟨E, hmap, (filter_sat hR E φ).1 h⟩
    · rintro ⟨v, hv, h⟩
      refine ⟨v.restrict {x | x ∈ xs}, ⟨?_, fun x hx => ?_⟩, (filter_sat hR _ φ).2
        ((filter_congr φ fun x hx => Val.restrict_agree v _ x (hb hx)).2 h)⟩
      · rw [← hv]; exact List.map_congr_left fun x hx => by simp [Val.restrict, hx]
      · simp only [Val.restrict] at hx; split at hx
        · assumption
        · exact absurd rfl hx

end

/-- **The meaning of a filter let has no other free variable than its parameters.** -/
theorem fv_letF_filter (c : Clause Voc) (xs : List Voc.𝕍) (hb : FBinds c xs) :
    (letF c xs).fv ⊆ {x | x ∈ xs} := by
  cases c with
  | guarded π φ =>
    intro x hx
    simp only [letF, fv_disjF, List.mem_map, Set.mem_setOf_eq] at hx
    obtain ⟨_, ⟨κ, hκ, rfl⟩, hx⟩ := hx
    rw [fv_exsF] at hx
    obtain ⟨hx, hn⟩ := hx
    simp only [UFormula.fv, fv_conjF, Set.mem_union] at hx
    by_contra hxs
    have hg : x ∈ Fin.guardVars κ := by
      rcases hx with hx | hx
      · exact hx
      · cases φ with
        | none => simp [optF, UFormula.fv] at hx
        | some f =>
          simp only [optF, fv_filterF] at hx
          exact ((hb κ hκ f rfl hx).resolve_left hxs)
    exact hn (List.mem_filter.2 ⟨(guardVarsL_mem κ x).2 hg, by simpa using hxs⟩)
  | filter φ =>
    simp only [letF, fv_filterF]; exact hb

/-! ### Aggregations -/

/-- Each conjunction of guards binds exactly the variables `V`, and the filter reads no other;
    without guards, `V` is the variables of the filter. -/
def ABinds (c : Clause Voc) (V : Set Voc.𝕍) : Prop :=
  match c with
  | .guarded π φ => ∀ κ ∈ π.toList, Fin.guardVars κ = V ∧ ∀ f ∈ φ, f.fv ⊆ V
  | .filter φ => φ.fv = V

theorem head_mem {α : Type} (π : NList α) : π.head ∈ π.toList := by
  simp [NList.toList]

theorem fv_clauseF (c : Clause Voc) (V : Set Voc.𝕍) (hb : ABinds c V) : (clauseF c).fv = V := by
  cases c with
  | filter φ => simp only [clauseF, fv_filterF]; exact hb
  | guarded π φ =>
    ext x
    simp only [clauseF, UFormula.fv, fv_disjF, List.mem_map, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨_, ⟨κ, hκ, rfl⟩, hx⟩ | hx)
      · rw [fv_conjF] at hx; rw [← (hb κ hκ).1]; exact hx
      · cases φ with
        | none => simp [optF, UFormula.fv] at hx
        | some f =>
          simp only [optF, fv_filterF] at hx
          exact (hb π.head (head_mem π)).2 f rfl hx
    · intro hx
      refine .inl ⟨_, ⟨π.head, head_mem π, rfl⟩, ?_⟩
      rw [fv_conjF]
      have := (hb π.head (head_mem π)).1
      rw [← this] at hx; exact hx

theorem lookup_cons_ne {β : Type} {x y : Voc.𝕍} (b : β) (l : List (Voc.𝕍 × β)) (h : x ≠ y) :
    List.lookup x ((y, b) :: l) = List.lookup x l := by
  rw [List.lookup_cons]
  have : (x == y) = false := by simp [h]
  rw [this]

theorem lookup_cons_self {β : Type} (y : Voc.𝕍) (b : β) (l : List (Voc.𝕍 × β)) :
    List.lookup y ((y, b) :: l) = some b := by
  rw [List.lookup_cons]; simp

theorem map_lookup {β : Type} : ∀ (ys : List Voc.𝕍) (l : List β), ys.Nodup → ys.length = l.length →
    ys.map (fun x => (ys.zip l).lookup x) = l.map some
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h
  | y :: ys, b :: l, hn, hl => by
    have hy : y ∉ ys := (List.nodup_cons.1 hn).1
    simp only [List.map_cons, List.zip_cons_cons, lookup_cons_self]
    rw [← map_lookup ys l (List.nodup_cons.1 hn).2 (by simpa using hl)]
    congr 1
    exact List.map_congr_left fun x hx => lookup_cons_ne b _ fun h => hy (h ▸ hx)

theorem toVec_ofFn {α : Type} {n : ℕ} (w : Fin n → α) : toVec n (List.ofFn w) = some w := by
  unfold toVec
  rw [dif_pos (List.length_ofFn)]
  congr 1; funext j; simp

theorem ofFn_of_toVec {α : Type} {n : ℕ} {l : List α} {y : Fin n → α} (h : toVec n l = some y) :
    List.ofFn y = l := by
  unfold toVec at h
  split at h
  · rename_i hl
    cases h
    exact List.ext_getElem (by simp [hl]) fun j h1 h2 => by simp
  · cases h

theorem mapM_id_some {α : Type} : ∀ l : List α, (l.map some).mapM id = some l
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, mapM_id_some l]

section
variable {S : Str Voc.toSignature} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

theorem clause_sem_iff (c : Clause Voc) (V : Set Voc.𝕍) (hb : ABinds c V) (v : Val Voc) :
    v ∈ c.sem R ↔ v.dom = V ∧ (clauseF c).sat S v i := by
  cases c with
  | filter φ =>
    have hb' : φ.fv = V := hb
    simp only [Clause.sem, Set.mem_setOf_eq, clauseF, hb', filter_sat hR]
  | guarded π φ =>
    have hopt : (∀ f ∈ φ, f.holds R v) ↔ (optF φ).sat S v i := by
      cases φ with
      | none => simp [optF, UFormula.sat]
      | some f => simp [optF, filter_sat hR]
    simp only [Clause.sem, Set.mem_setOf_eq, clauseF, UFormula.sat, disjF_sat, List.mem_map, hopt]
    constructor
    · rintro ⟨⟨κ, hκ, hv⟩, hf⟩
      obtain ⟨hd, hs⟩ := (guard_sem hR κ v).1 hv
      exact ⟨hd.trans (hb κ hκ).1, ⟨_, ⟨κ, hκ, rfl⟩, (conjF_sat _).2 hs⟩, hf⟩
    · rintro ⟨hd, ⟨_, ⟨κ, hκ, rfl⟩, hc⟩, hf⟩
      exact ⟨⟨κ, hκ, (guard_sem hR κ v).2 ⟨hd.trans (hb κ hκ).1.symm, (conjF_sat _).1 hc⟩⟩, hf⟩

/-- What an aggregation over the group `G` gives. -/
def AggOut (g : Voc.Ω) (ss : List (Term Voc)) (G : Set (Val Voc)) (w : Fin (Voc.ι' g).2 → Voc.𝔻) : Prop :=
  ∃ hfin : G.Finite, ∃ M : Multiset (Fin (Voc.ι' g).1 → Voc.𝔻),
    M.map some = hfin.toFinset.val.map (fun v => (Term.evalList v ss).bind (toVec _)) ∧ w ∈ Voc.ωhat g M

/-- **The rows of an aggregation are the values of its groups and outputs `ys` where its
    formula holds.** -/
theorem agg_rows {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {g : Voc.Ω}
    {ss : List (Term Voc)} {gs : List Voc.𝕍} {c : Clause Voc} (V : Set Voc.𝕍) (hb : ABinds c V)
    (ys : List Voc.𝕍) (hyn : ys.Nodup) (hdis : ∀ y ∈ ys, y ∉ gs) (hlen : ys.length = (Voc.ι' g).2)
    (T : Tables Voc) (τ : ℕ) (row : List Voc.𝔻) :
    row ∈ Eval (.agg ℓ p cols g ss gs c) R T τ ↔
      ∃ v : Val Voc, (gs ++ ys).map v = row.map some ∧ (UFormula.agg ys g ss gs (clauseF c)).sat S v i := by
  have hfv := fv_clauseF c V hb
  have hgrp : ∀ u : Val Voc, {v' | v' ∈ c.sem R ∧ gs.map v' = gs.map u} =
      {v' : Val Voc | (∀ x, (v' x).isSome ↔ x ∈ (clauseF c).fv) ∧ gs.map v' = gs.map u ∧
        (clauseF c).sat S v' i} := by
    intro u; ext v'
    simp only [Set.mem_setOf_eq, clause_sem_iff hR c V hb, hfv]
    constructor
    · rintro ⟨⟨hd, hs⟩, hg⟩; exact ⟨fun x => by rw [← hd]; rfl, hg, hs⟩
    · rintro ⟨hd, hg, hs⟩; exact ⟨⟨Set.ext fun x => hd x, hs⟩, hg⟩
  constructor
  · rintro ⟨vb, hvb, gv, hgv, hfin, M, hM, w, hw, rfl⟩
    have hA : AggOut g ss {v' | v' ∈ c.sem R ∧ gs.map v' = gs.map vb} w := ⟨hfin, M, hM, hw⟩
    let v : Val Voc := fun x => if x ∈ gs then vb x else (ys.zip (List.ofFn w)).lookup x
    have hgs : gs.map v = gs.map vb := List.map_congr_left fun x hx => by simp [v, hx]
    have hys : ys.map v = (List.ofFn w).map some := by
      rw [← map_lookup ys _ hyn (by simp [hlen])]
      exact List.map_congr_left fun x hx => by simp [v, hdis x hx]
    rw [hgrp vb, ← hgs] at hA
    obtain ⟨h𝒢, M', hM', hw'⟩ := hA
    refine ⟨v, ?_, ⟨vb, ?_⟩, h𝒢, M', hM', w, ?_, hw'⟩
    · rw [List.map_append, List.map_append, hgs, hys, proj_iff.1 hgv]
    · rw [← hgrp v, hgs]; exact ⟨hvb, rfl⟩
    · rw [hys, mapM_id_some]; simp [toVec_ofFn]
  · rintro ⟨v, hv, ⟨v0, hv0⟩, h𝒢, M, hM, y, hy, hyw⟩
    have hA : AggOut g ss {v' : Val Voc | (∀ x, (v' x).isSome ↔ x ∈ (clauseF c).fv) ∧
        gs.map v' = gs.map v ∧ (clauseF c).sat S v' i} y := ⟨h𝒢, M, hM, hyw⟩
    rw [← hgrp v] at hv0 hA
    obtain ⟨hv0c, hg0⟩ := hv0
    rw [List.map_append] at hv
    have hl : (gs.map v).length = (row.take gs.length).length := by
      have := congrArg List.length hv
      simp only [List.length_append, List.length_map] at this
      simp only [List.length_map, List.length_take]; omega
    have hsplit : gs.map v ++ ys.map v = (row.take gs.length).map some ++ (row.drop gs.length).map some := by
      rw [hv, ← List.map_append, List.take_append_drop]
    obtain ⟨h1, h2⟩ := List.append_inj hsplit (by simpa using hl)
    rw [← hg0] at hA
    obtain ⟨hfin, M', hM', hw'⟩ := hA
    refine ⟨v0, hv0c, row.take gs.length, proj_iff.2 (hg0.trans h1), hfin, M', hM', y, hw', ?_⟩
    rw [h2, mapM_id_some] at hy
    simp only [Option.bind_some] at hy
    rw [ofFn_of_toVec hy, List.take_append_drop]

end

end EnfflashVerified.Mean
