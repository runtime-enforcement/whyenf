/-
  `acSimplify` keeps the meaning of plain formulas (`acSimplify_sound`): the formula it gives
  holds exactly where the formula given does, on every structure, and has no other free
  variables. Formulas equal for `==` have the same translation (`formula_beq`).
-/
import Proof.Compiler.PastUnder

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-! ## The formulas simplified -/

/-- Which formulas: `none` for plain ones; `some p` for those that may also have lets and
    aggregations, the variables of each aggregation's body being among those of `p`. -/
abbrev Allowed := Option (Efc.TVar → Bool)

/-- An aggregation of this body is allowed. -/
def Allowed.body : Allowed → Enf.TF → Bool
  | none, _ => false
  | some p, f => (Efc.F.allVars f).all p

mutual
/-- `f` is a formula without instances (`pred'`, `flet'`) that `P` allows. -/
def acOkF (P : Allowed) : Enf.TF → Bool
  | .mk f _ => acOkForm P f
def acOkForm (P : Allowed) : Efc.Form Efc.TVar Unit → Bool
  | .TT | .FF | .eqConst .. | .pred .. => true
  | .pred' .. | .flet' .. => false
  | .flet _ _ _ f g => P.isSome && acOkF P f && acOkF P g
  | .agg _ _ _ _ f | .top _ _ _ _ f => P.body f && acOkF P f
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f
  | .historically _ f | .always _ f | .type f _ | .label _ f => acOkF P f
  | .and _ fs | .or _ fs => acOkL P fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => acOkF P f && acOkF P g
def acOkL (P : Allowed) : List Enf.TF → Bool
  | [] => true
  | f :: fs => acOkF P f && acOkL P fs
end

mutual
theorem acOkF_none : ∀ f : Enf.TF, acOkF none f = f.plain
  | .mk f _ => by rw [acOkF, Efc.F.plain]; exact acOkForm_none f
theorem acOkForm_none : ∀ f : Efc.Form Efc.TVar Unit, acOkForm none f = f.plain
  | .TT | .FF | .eqConst .. | .pred .. | .pred' .. | .flet' .. => rfl
  | .flet .. | .agg .. | .top .. => by simp [acOkForm, Efc.Form.plain, Allowed.body]
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f
  | .historically _ f | .always _ f | .type f _ | .label _ f => by rw [acOkForm, Efc.Form.plain, acOkF_none f]
  | .and _ fs | .or _ fs => by rw [acOkForm, Efc.Form.plain, acOkL_none fs]
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by rw [acOkForm, Efc.Form.plain, acOkF_none f, acOkF_none g]
theorem acOkL_none : ∀ fs : List Enf.TF, acOkL none fs = Efc.F.plainList fs
  | [] => rfl
  | f :: fs => by rw [acOkL, Efc.F.plainList, acOkF_none f, acOkL_none fs]
end

variable {P : Allowed}

/-! ## Compiler formulas, read through their translation -/

/-- The formula `f` holds. -/
def T (N : Names Efc.TVar V) (f : Enf.TF) (σ : Draft.Str S.voc) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : Prop :=
  ∃ φ, formula N f = some φ ∧ φ.sat σ v i

/-- The free variables of `f`. -/
def TV (N : Names Efc.TVar V) (f : Enf.TF) : Set S.voc.𝕍 := {y | ∃ φ, formula (S := S) N f = some φ ∧ y ∈ φ.fv}

/-- `f` has a translation. -/
def Tr (N : Names Efc.TVar V) (f : Enf.TF) : Prop := ∃ φ : UFormula S.voc, formula N f = some φ

/-- `g` means what `f` does, and has no other free variables. -/
def Sim (N : Names Efc.TVar V) (f g : Enf.TF) : Prop :=
  Tr (S := S) N g ∧ (∀ σ v i, T (S := S) N g σ v i ↔ T N f σ v i) ∧ TV (S := S) N g ⊆ TV N f

theorem T_of {f : Enf.TF} {φ : UFormula S.voc} (h : formula N f = some φ) {σ v i} :
    T N f σ v i ↔ φ.sat σ v i :=
  ⟨fun ⟨ψ, hψ, hs⟩ => by rw [h] at hψ; cases hψ; exact hs, fun hs => ⟨φ, h, hs⟩⟩

theorem TV_of {f : Enf.TF} {φ : UFormula S.voc} (h : formula N f = some φ) : TV N f = φ.fv := by
  ext y; exact ⟨fun ⟨ψ, hψ, hy⟩ => by rw [h] at hψ; cases hψ; exact hy, fun hy => ⟨φ, h, hy⟩⟩

theorem Sim.refl {f : Enf.TF} (h : Tr (S := S) N f) : Sim (S := S) N f f := ⟨h, fun _ _ _ => Iff.rfl, le_rfl⟩

theorem Sim.trans {f g k : Enf.TF} (h1 : Sim (S := S) N f g) (h2 : Sim (S := S) N g k) : Sim (S := S) N f k :=
  ⟨h2.1, fun σ v i => (h2.2.1 σ v i).trans (h1.2.1 σ v i), h2.2.2.trans h1.2.2⟩

/-! ## Lists: conjunctions and disjunctions -/

theorem conj_iff : ∀ (fs : List Enf.TF) {φ : UFormula S.voc}, conj N fs = some φ →
    (∀ f ∈ fs, Tr (S := S) N f) ∧ (∀ σ v i, φ.sat σ v i ↔ ∀ f ∈ fs, T N f σ v i) ∧
      φ.fv = {y | ∃ f ∈ fs, y ∈ TV (S := S) N f}
  | [], φ, h => by
    simp only [conj, Option.some.injEq] at h; subst h
    refine ⟨(fun f hf => by cases hf), (fun _ _ _ => by simp [Draft.Formula.sat]), ?_⟩
    ext y; simp [Draft.Formula.fv]
  | [g], φ, h => by
    simp only [conj] at h
    refine ⟨fun f hf => by rw [List.mem_singleton.1 hf]; exact ⟨φ, h⟩, fun σ v i => ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq, T_of h]
    · ext y; simp [TV_of h]
  | g :: g' :: fs, φ, h => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := conj_iff (g' :: fs) hb
    refine ⟨fun f hf => ?_, fun σ v i => ?_, ?_⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨a, ha⟩
      · exact h1 f hf
    · simp only [Draft.Formula.sat, h2 σ v i, List.forall_mem_cons, T_of ha]
    · ext y
      simp only [Draft.Formula.fv, Set.mem_union, h3, Set.mem_setOf_eq]
      constructor
      · rintro (hy | ⟨f, hf, hy⟩)
        · exact ⟨g, .head _, by rw [TV_of ha]; exact hy⟩
        · exact ⟨f, .tail _ hf, hy⟩
      · rintro ⟨f, hf, hy⟩
        rcases List.mem_cons.1 hf with rfl | hf
        · left; rw [TV_of ha] at hy; exact hy
        · exact .inr ⟨f, hf, hy⟩

theorem conj_some : ∀ (fs : List Enf.TF), (∀ f ∈ fs, Tr (S := S) N f) → ∃ φ : UFormula S.voc, conj N fs = some φ
  | [], _ => ⟨_, rfl⟩
  | [g], h => h g (.head _)
  | g :: g' :: fs, h => by
    obtain ⟨a, ha⟩ := h g (.head _)
    obtain ⟨b, hb⟩ := conj_some (g' :: fs) fun f hf => h f (.tail _ hf)
    exact ⟨.and a b, by simp only [conj, ha, hb, Option.bind_eq_bind, Option.bind_some]⟩

theorem disj_iff : ∀ (fs : List Enf.TF) {φ : UFormula S.voc}, disj N fs = some φ →
    (∀ f ∈ fs, Tr (S := S) N f) ∧ (∀ σ v i, φ.sat σ v i ↔ ∃ f ∈ fs, T N f σ v i) ∧
      φ.fv = {y | ∃ f ∈ fs, y ∈ TV (S := S) N f}
  | [], φ, h => by
    simp only [disj, Option.some.injEq] at h; subst h
    refine ⟨(fun f hf => by cases hf), (fun _ _ _ => by simp [UFormula.bot, Draft.Formula.sat]), ?_⟩
    ext y; simp [UFormula.bot, Draft.Formula.fv]
  | [g], φ, h => by
    simp only [disj] at h
    refine ⟨fun f hf => by rw [List.mem_singleton.1 hf]; exact ⟨φ, h⟩, fun σ v i => ?_, ?_⟩
    · simp only [List.mem_singleton, exists_eq_left, T_of h]
    · ext y; simp [TV_of h]
  | g :: g' :: fs, φ, h => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := disj_iff (g' :: fs) hb
    refine ⟨fun f hf => ?_, fun σ v i => ?_, ?_⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨a, ha⟩
      · exact h1 f hf
    · simp only [UFormula.or, Draft.Formula.sat, h2 σ v i]
      constructor
      · intro hn
        by_cases ha' : a.sat σ v i
        · exact ⟨g, .head _, (T_of ha).2 ha'⟩
        · by_cases hb' : ∃ f ∈ g' :: fs, T N f σ v i
          · obtain ⟨f, hf, ht⟩ := hb'; exact ⟨f, .tail _ hf, ht⟩
          · exact absurd ⟨ha', hb'⟩ hn
      · rintro ⟨f, hf, ht⟩ ⟨ha', hb'⟩
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ha' ((T_of ha).1 ht)
        · exact hb' ⟨f, hf, ht⟩
    · ext y
      simp only [UFormula.or, Draft.Formula.fv, Set.mem_union, h3, Set.mem_setOf_eq]
      constructor
      · rintro (hy | ⟨f, hf, hy⟩)
        · exact ⟨g, .head _, by rw [TV_of ha]; exact hy⟩
        · exact ⟨f, .tail _ hf, hy⟩
      · rintro ⟨f, hf, hy⟩
        rcases List.mem_cons.1 hf with rfl | hf
        · left; rw [TV_of ha] at hy; exact hy
        · exact .inr ⟨f, hf, hy⟩

theorem disj_some : ∀ (fs : List Enf.TF), (∀ f ∈ fs, Tr (S := S) N f) → ∃ φ : UFormula S.voc, disj N fs = some φ
  | [], _ => ⟨_, rfl⟩
  | [g], h => h g (.head _)
  | g :: g' :: fs, h => by
    obtain ⟨a, ha⟩ := h g (.head _)
    obtain ⟨b, hb⟩ := disj_some (g' :: fs) fun f hf => h f (.tail _ hf)
    exact ⟨UFormula.or a b, by simp only [disj, ha, hb, Option.bind_eq_bind, Option.bind_some]⟩

/-! ## Equal formulas -/

theorem tvar_beq {x y : Efc.TVar} (h : (x == y) = true) : x = y := by
  change (x.1 == y.1 && x.2 == y.2) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext h.1 h.2

theorem tvars_beq : ∀ {xs ys : List Efc.TVar}, (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.cons_beq_cons, Bool.and_eq_true] at h
    rw [tvar_beq h.1, tvars_beq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- Constants equal for `==` have the same value (floats compare by their bits). -/
def DomOk (N : Names Efc.TVar V) : Prop := ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b

variable (hN : DomOk N)
include hN

mutual
theorem term_beq : ∀ a b : Efc.Term Efc.TVar, Efc.Term.beq a b = true → term (S := S) N a = term N b
  | .var x, .var y, h => by
    simp only [Efc.Term.beq] at h; rw [tvar_beq h]
  | .const c, .const d, h => by
    simp only [Efc.Term.beq] at h; simp only [term, hN c d h]
  | .app f ts, .app g us, h => by
    simp only [Efc.Term.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [term, term, terms_beq ts us h]
  | .var _, .const _, h | .var _, .app _ _, h | .const _, .var _, h | .const _, .app _ _, h
  | .app _ _, .var _, h | .app _ _, .const _, h => by simp [Efc.Term.beq] at h

theorem terms_beq : ∀ xs ys : List (Efc.Term Efc.TVar), Efc.Term.beqList xs ys = true →
    terms (S := S) N xs = terms N ys
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
    simp only [Efc.Term.beqList, Bool.and_eq_true] at h
    simp only [terms, term_beq a b h.1, terms_beq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Efc.Term.beqList] at h
end

theorem terms_beq' {xs ys : List (Efc.Term Efc.TVar)} (h : (xs == ys) = true) : terms (S := S) N xs = terms N ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => simp at h
  | cons a xs ih => cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.cons_beq_cons, Bool.and_eq_true] at h
      simp only [terms, term_beq hN a b h.1, ih h.2]

theorem conj_congr : ∀ {fs gs : List Enf.TF}, List.Forall₂ (fun f g => formula (S := S) N f = formula N g) fs gs →
    conj (S := S) N fs = conj N gs ∧ disj (S := S) N fs = disj N gs
  | [], [], _ => ⟨rfl, rfl⟩
  | [f], [g], .cons h .nil => ⟨by simp [conj, h], by simp [disj, h]⟩
  | f :: f' :: fs, g :: g' :: gs, .cons h hs => by
    obtain ⟨h1, h2⟩ := conj_congr hs
    exact ⟨by simp only [conj, h, h1], by simp only [disj, h, h2]⟩
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

mutual
theorem formula_beqP : ∀ (f g : Enf.TF), Efc.F.beq f g = true → acOkF P f = true →
    formula (S := S) N f = formula N g
  | .mk f _, .mk g _, h, hp => by
    simp only [Efc.F.beq, Bool.and_eq_true] at h
    simp only [formula]; exact form_beq f g h.1 hp

theorem form_beq : ∀ (f g : Efc.Form Efc.TVar Unit), Efc.Form.beq f g = true → acOkForm P f = true →
    form (S := S) N f = form N g
  | .TT, g, h, _ => by cases g <;> simp_all [Efc.Form.beq]
  | .FF, g, h, _ => by cases g <;> simp_all [Efc.Form.beq]
  | .eqConst t d, g, h, _ => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i t' d'
    have := term_beq (S := S) hN t t' h.1
    simp only [form, this, hN d d' h.2]
  | .pred e ts, g, h, _ => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [form, terms_beq' hN h]
  | .pred' e ts _, g, h, _ => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h⟩, -⟩ := h
    simp only [form, terms_beq' hN h]
  | .neg f, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true] at h
    simp only [acOkForm] at hp
    simp only [form, formula_beqP f _ h hp]
  | .and s fs, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [acOkForm] at hp
    simp only [form, (conj_congr hN (list_beq fs _ h hp)).1]
  | .or s fs, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [acOkForm] at hp
    simp only [form, (conj_congr hN (list_beq fs _ h hp)).2]
  | .imp s f1 f2, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, formula_beqP f1 _ h1 hp.1, formula_beqP f2 _ h2 hp.2]
  | .exists x f, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨hx, h⟩ := h
    simp only [acOkForm] at hp
    simp only [form, tvar_beq hx, formula_beqP f _ h hp]
  | .forall x f, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨hx, h⟩ := h
    simp only [acOkForm] at hp
    simp only [form, tvar_beq hx, formula_beqP f _ h hp]
  | .prev i f, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [acOkForm] at hp
    simp only [form, formula_beqP f _ h hp]
  | .next i f, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [acOkForm] at hp
    simp only [form, formula_beqP f _ h hp]
  | .once i f, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [acOkForm] at hp
    simp only [form, formula_beqP f _ h hp]
  | .eventually i f, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [acOkForm] at hp
    simp only [form, formula_beqP f _ h hp]
  | .historically i f, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [acOkForm] at hp
    simp only [form, formula_beqP f _ h hp]
  | .always i f, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [acOkForm] at hp
    simp only [form, formula_beqP f _ h hp]
  | .since s i f1 f2, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨-, rfl⟩, h1⟩, h2⟩ := h
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, formula_beqP f1 _ h1 hp.1, formula_beqP f2 _ h2 hp.2]
  | .until s i f1 f2, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨-, rfl⟩, h1⟩, h2⟩ := h
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, formula_beqP f1 _ h1 hp.1, formula_beqP f2 _ h2 hp.2]
  | .type f _, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [acOkForm] at hp
    simp only [form, formula_beqP f _ h.1 hp]
  | .label _ f, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [acOkForm] at hp
    simp only [form, formula_beqP f _ h.2 hp]
  | .agg s op x y b, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hs, rfl⟩, hx⟩, hy⟩, hb⟩ := h
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, hs, hy, term_beq hN _ _ hx, formula_beqP b _ hb hp.2]
  | .top s op x y b, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hs, rfl⟩, hx⟩, hy⟩, hb⟩ := h
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, hs, hy, terms_beq' hN hx, formula_beqP b _ hb hp.2]
  | .flet r e vs a b, g, h, hp => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, -⟩, hv⟩, ha⟩, hb⟩ := h
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, hv, formula_beqP a _ ha hp.1.2, formula_beqP b _ hb hp.2]
  | .flet' .., _, _, hp => by simp [acOkForm] at hp

theorem list_beq : ∀ (fs gs : List Enf.TF), Efc.listBeq fs gs = true → acOkL P fs = true →
    List.Forall₂ (fun f g => formula (S := S) N f = formula N g) fs gs
  | [], [], _, _ => .nil
  | f :: fs, g :: gs, h, hp => by
    simp only [Efc.listBeq, Bool.and_eq_true] at h
    simp only [acOkL, Bool.and_eq_true] at hp
    exact .cons (formula_beqP f g h.1 hp.1) (list_beq fs gs h.2 hp.2)
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [Efc.listBeq] at h
end

/-- **Equal plain formulas mean the same.** -/
theorem formula_beq (f g : Enf.TF) (h : Efc.F.beq f g = true) (hp : f.plain = true) :
    formula (S := S) N f = formula N g :=
  formula_beqP (P := none) hN f g h (by rw [acOkF_none]; exact hp)

/-- **Equal let bodies that are one aggregation mean the same.** -/
theorem formula_beq_agg :
    ∀ (f g : Enf.TF), F.beq f g = true → f.aggPlain = true → formula (S := S) N f = formula N g
  | .mk f _, .mk g _, h, ha => by
    simp only [Efc.F.beq, Bool.and_eq_true] at h
    obtain ⟨h, -⟩ := h
    cases f with
    | agg s op x y b =>
      cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hx⟩, hy⟩, hb⟩ := h
      try rw [tvars_beq hy]
      try subst hy
      simp only [Efc.F.aggPlain] at ha
      simp only [formula, form, term_beq hN _ _ hx, formula_beq hN _ _ hb ha]
    | top s op x y b =>
      cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hx⟩, hy⟩, hb⟩ := h
      try rw [tvars_beq hy]
      try subst hy
      simp only [Efc.F.aggPlain] at ha
      simp only [formula, form, terms_beq' hN hx, formula_beq hN _ _ hb ha]
    | _ => simp [Efc.F.aggPlain] at ha

/-- **Equal let bodies mean the same**, plain or one aggregation. -/
theorem formula_beq_body {f g : Enf.TF} (h : F.beq f g = true)
    (hp : f.plain = true ∨ f.aggPlain = true) : formula (S := S) N f = formula N g :=
  hp.elim (formula_beq hN f g h) (formula_beq_agg hN f g h)

omit hN in
theorem contains_beq {fs : List Enf.TF} {f : Enf.TF} (h : fs.contains f = true) : ∃ g ∈ fs, (f == g) = true := by
  induction fs with
  | nil => simp at h
  | cons g fs ih =>
    simp only [List.contains_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨g, .head _, h⟩
    · obtain ⟨g', hg', h'⟩ := ih h; exact ⟨g', .tail _ hg', h'⟩

omit hN in
theorem stableDedup_spec (fs : List Enf.TF) :
    (∀ g ∈ Efc.stableDedup fs, g ∈ fs) ∧ ∀ f ∈ fs, ∃ g ∈ Efc.stableDedup fs, f = g ∨ (f == g) = true := by
  have key : ∀ (acc : List Enf.TF) (fs : List Enf.TF),
      let r := fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) acc
      (∀ g ∈ r, g ∈ acc ∨ g ∈ fs) ∧ (∀ g ∈ acc, g ∈ r) ∧ ∀ f ∈ fs, ∃ g ∈ r, f = g ∨ (f == g) = true := by
    intro acc fs
    induction fs generalizing acc with
    | nil => exact ⟨fun g hg => .inl hg, fun g hg => hg, fun f hf => by cases hf⟩
    | cons f fs ih =>
      simp only [List.foldl_cons]
      split
      · rename_i hc
        obtain ⟨h1, h2, h3⟩ := ih acc
        refine ⟨fun g hg => (h1 g hg).elim .inl (fun h => .inr (.tail _ h)), h2, fun f' hf' => ?_⟩
        rcases List.mem_cons.1 hf' with rfl | hf'
        · obtain ⟨g, hg, hb⟩ := contains_beq hc; exact ⟨g, h2 g hg, .inr hb⟩
        · exact h3 f' hf'
      · obtain ⟨h1, h2, h3⟩ := ih (f :: acc)
        refine ⟨fun g hg => ?_, fun g hg => h2 g (.tail _ hg), fun f' hf' => ?_⟩
        · rcases h1 g hg with h | h
          · rcases List.mem_cons.1 h with rfl | h
            · exact .inr (.head _)
            · exact .inl h
          · exact .inr (.tail _ h)
        · rcases List.mem_cons.1 hf' with rfl | hf'
          · exact ⟨f', h2 f' (.head _), .inl rfl⟩
          · exact h3 f' hf'
  obtain ⟨h1, -, h3⟩ := key [] fs
  refine ⟨fun g hg => ?_, fun f hf => ?_⟩
  · rcases h1 g (List.mem_reverse.1 hg) with h | h
    · cases h
    · exact h
  · obtain ⟨g, hg, h⟩ := h3 f hf; exact ⟨g, List.mem_reverse.2 hg, h⟩

omit hN in
/-- What `removeSubsumed` keeps comes from the list, and implies (in any order `Imp` that the
    inclusion of parts gives) each formula of the list. -/
theorem removeSubsumed_spec (partsOf : Enf.TF → List Enf.TF) (fs : List Enf.TF) :
    (∀ g ∈ Efc.removeSubsumed partsOf fs, g ∈ fs) ∧
    ∀ (Imp : Enf.TF → Enf.TF → Prop), (∀ f, Imp f f) → (∀ f g k, Imp f g → Imp g k → Imp f k) →
      (∀ g ∈ fs, ∀ f ∈ fs, ((partsOf g).all fun c => (partsOf f).contains c) = true → Imp g f) →
      ∀ f ∈ fs, ∃ g ∈ Efc.removeSubsumed partsOf fs, Imp g f := by
  have hmem : ∀ g, g ∈ Efc.removeSubsumed partsOf fs ↔ ∃ i, (g, i) ∈ fs.zipIdx ∧
      ¬ (fs.zipIdx.any fun (g', j) => j != i && (partsOf g').all (fun c => (partsOf g).contains c) &&
        ((partsOf g').length < (partsOf g).length ||
          ((partsOf g').length == (partsOf g).length && j < i))) = true := by
    intro g
    simp only [Efc.removeSubsumed, List.mem_filterMap]
    constructor
    · rintro ⟨⟨g', i⟩, hm, h⟩
      split at h
      · cases h
      · cases h; exact ⟨i, hm, by assumption⟩
    · rintro ⟨i, hm, h⟩
      exact ⟨(g, i), hm, by simp [h]⟩
  refine ⟨fun g hg => ?_, fun Imp hrefl htrans hsub => ?_⟩
  · obtain ⟨i, hm, -⟩ := (hmem g).1 hg
    exact (List.mem_zipIdx' hm).2 ▸ List.getElem_mem _
  · let K := fs.length
    have main : ∀ m, ∀ f i, (f, i) ∈ fs.zipIdx → (partsOf f).length * K + i < m →
        ∃ g ∈ Efc.removeSubsumed partsOf fs, Imp g f := by
      intro m
      induction m with
      | zero => intro f i _ h; omega
      | succ m ih =>
        intro f i hfi hlt
        by_cases hk : (fs.zipIdx.any fun (g', j) => j != i && (partsOf g').all (fun c => (partsOf f).contains c) &&
            ((partsOf g').length < (partsOf f).length ||
              ((partsOf g').length == (partsOf f).length && j < i))) = true
        · rw [List.any_eq_true] at hk
          obtain ⟨⟨g', j⟩, hgj, hc⟩ := hk
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
            decide_eq_true_eq] at hc
          obtain ⟨⟨-, hall⟩, hord⟩ := hc
          have hj : j < K := (List.mem_zipIdx' hgj).1
          have hi : i < K := (List.mem_zipIdx' hfi).1
          have hlt' : (partsOf g').length * K + j < m := by
            rcases hord with h | ⟨h, h'⟩
            · have : (partsOf g').length * K + K ≤ (partsOf f).length * K := by
                have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt h)
                simpa [Nat.succ_mul] using this
              omega
            · rw [h]; omega
          obtain ⟨g, hg, himp⟩ := ih g' j hgj hlt'
          have hg'm : g' ∈ fs := (List.mem_zipIdx' hgj).2 ▸ List.getElem_mem _
          have hfm : f ∈ fs := (List.mem_zipIdx' hfi).2 ▸ List.getElem_mem _
          exact ⟨g, hg, htrans _ _ _ himp (hsub g' hg'm f hfm hall)⟩
        · exact ⟨f, (hmem f).2 ⟨i, hfi, hk⟩, hrefl f⟩
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    have hz : (fs[i], i) ∈ fs.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simp
    exact main _ fs[i] i hz (Nat.lt_succ_self _)

end EnfflashVerified
