/-
  C1, first step: the filter of a trigger (`Efc.EF.filterOf`). The filters of the compiler's
  `.ef` programs mean formulas (`feF`), given the numbers of their names, which agree with
  those of the formula (`Compat`); a comparison is a relation of the structure, which must
  hold when the comparison does (`CmpOk`). Then a trigger's filter that `filterWeaker`
  accepts implies its translation (`filterOf_weaker`).
-/
import Spec.Formula
import Efc.Compile
import Proof.Compiler.PastUnder
import Spec.Env

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V}

variable (M : EFNames V)

mutual
def teT : EF.TE → Term S.voc.toNames
  | .var x => .var (M.var x)
  | .lit c => .const (M.val c)
  | .app f ts => .app (M.fn f) (teTs ts)

def teTs : List EF.TE → List (Term S.voc.toNames)
  | [] => []
  | t :: ts => teT t :: teTs ts
end

/-- The meaning of a filter. -/
def feF : EF.FE → UFormula S.voc
  | .bool true => .top
  | .bool false => UFormula.bot
  | .lookup n ts => .pred (M.rel n) (teTs M ts)
  | .cmp l op r => .pred (M.cmp op) [teT M l, teT M r]
  | .and a b => .and (feF a) (feF b)
  | .or a b => UFormula.or (feF a) (feF b)
  | .not a => .neg (feF a)

/-- The names of the program are those of the formula. -/
structure Compat (N : Names Efc.TVar V) : Prop where
  rel : ∀ e, M.rel (EF.san e) = N.ev e
  var : ∀ x : Efc.TVar, M.var (EF.san x.1) = N.var x
  fn : ∀ f, M.fn f = N.fn f
  val : ∀ d, M.val (EF.domToEf d) = N.dom d

/-- The comparisons hold in the structure `σ` as the functions say. -/
structure CmpOk (N : Names Efc.TVar V) (σ : Draft.Str S.voc) : Prop where
  relop : ∀ (t : Efc.Enf.TT) (c : Efc.Dom) (l : EF.TE) (op : EF.Cmp) (r : EF.TE),
    EF.tryRelop t c = some (l, op, r) → ∀ v i,
      (Draft.Formula.pred (M.cmp op) [teT (S := S) M l, teT M r]).sat σ v i ↔
        (Draft.Formula.eq (term (S := S) N t) (N.dom c)).sat σ v i
  eq : ∀ (a : Term S.voc.toNames) (c : V) v i,
    (Draft.Formula.pred (M.cmp .eq) [a, .const c]).sat σ v i ↔ (Draft.Formula.eq a c).sat σ v i
  /-- Equality of two terms. -/
  eqT : ∀ (a b : Term S.voc.toNames) v i,
    (Draft.Formula.pred (M.cmp .eq) [a, b]).sat σ v i ↔ Term.eval S.voc v a = Term.eval S.voc v b

variable {M} {N : Names Efc.TVar V} (hC : Compat M N)
include hC

theorem teT_term : ∀ t : Efc.Enf.TT, teT (S := S) M (EF.termToEf t) = term N t
  | .var x => by simp [EF.termToEf, teT, term, hC.var]
  | .const d => by simp [EF.termToEf, teT, term, hC.val]
  | .app f ts => by
    simp only [EF.termToEf, teT, term, hC.fn]
    rw [teTs_terms ts]
where
  teTs_terms : ∀ ts : List Efc.Enf.TT, teTs (S := S) M (EF.termsToEf ts) = terms N ts
    | [] => rfl
    | t :: ts => by simp only [EF.termsToEf, teTs, terms, teT_term t, teTs_terms ts]

theorem teTs_map (ts : List Efc.Enf.TT) : teTs (S := S) M (ts.map EF.termToEf) = terms N ts := by
  rw [← EF.termsToEf_eq]; exact teT_term.teTs_terms hC ts

omit hC in
/-- The trigger's formula `φ` implies the filter's (`pos`), or the converse (`¬pos`), on `σ`. -/
def FRel (σ : Draft.Str S.voc) (pos : Bool) (φ : UFormula S.voc) (e : EF.FE) : Prop :=
  ∀ v i, (pos = true → φ.sat σ v i → (feF M e).sat σ v i) ∧ (pos = false → (feF M e).sat σ v i → φ.sat σ v i)

omit hC in
theorem foldAnd_sat (σ : Draft.Str S.voc) (v : S.voc.𝕍 → S.voc.𝔻) (i : ℕ) :
    ∀ (es : List EF.FE) (acc : EF.FE), (feF M (es.foldl EF.FE.and acc)).sat σ v i ↔
      (feF M acc).sat σ v i ∧ ∀ e ∈ es, (feF M e).sat σ v i
  | [], acc => by simp
  | e :: es, acc => by
    rw [List.foldl_cons, foldAnd_sat σ v i es]
    simp only [feF, Draft.Formula.sat, List.mem_cons, forall_eq_or_imp]
    tauto

omit hC in
theorem foldOr_sat (σ : Draft.Str S.voc) (v : S.voc.𝕍 → S.voc.𝔻) (i : ℕ) :
    ∀ (es : List EF.FE) (acc : EF.FE), (feF M (es.foldl EF.FE.or acc)).sat σ v i ↔
      (feF M acc).sat σ v i ∨ ∃ e ∈ es, (feF M e).sat σ v i
  | [], acc => by simp
  | e :: es, acc => by
    rw [List.foldl_cons, foldOr_sat σ v i es]
    simp only [feF, UFormula.or, Draft.Formula.sat, List.mem_cons, exists_eq_or_imp]
    tauto

omit hC in
theorem conjF_cons (σ : Draft.Str S.voc) (v : S.voc.𝕍 → S.voc.𝔻) (i : ℕ) (e : EF.FE) (es : List EF.FE) :
    (feF M (EF.foldConj (e :: es) true EF.FE.and)).sat σ v i ↔
      (feF M e).sat σ v i ∧ (feF M (EF.foldConj es true EF.FE.and)).sat σ v i := by
  simp only [EF.foldConj]
  rw [foldAnd_sat]
  cases es with
  | nil => simp [feF, Draft.Formula.sat]
  | cons e' es => rw [foldAnd_sat]; simp only [List.mem_cons, forall_eq_or_imp]; try tauto

omit hC in
theorem disjF_cons (σ : Draft.Str S.voc) (v : S.voc.𝕍 → S.voc.𝔻) (i : ℕ) (e : EF.FE) (es : List EF.FE) :
    (feF M (EF.foldConj (e :: es) false EF.FE.or)).sat σ v i ↔
      (feF M e).sat σ v i ∨ (feF M (EF.foldConj es false EF.FE.or)).sat σ v i := by
  simp only [EF.foldConj]
  rw [foldOr_sat]
  cases es with
  | nil => simp [feF, UFormula.bot, Draft.Formula.sat]
  | cons e' es => rw [foldOr_sat]; simp only [List.mem_cons, exists_eq_or_imp]; try tauto

omit hC in
theorem frel_conj {σ : Draft.Str S.voc} {pos : Bool} :
    ∀ {fs : List Efc.Enf.TF},
    List.Forall (fun f => ∀ φ, formula (S := S) N f = some φ → FRel (M := M) σ pos φ (EF.filterOf f)) fs →
    ∀ φ, conj (S := S) N fs = some φ → FRel (M := M) σ pos φ (EF.foldConj (EF.filterOfList fs) true EF.FE.and)
  | [], _, φ, h => by
    simp only [conj, Option.some.injEq] at h; subst h
    intro v i; simp [EF.filterOfList, EF.foldConj, feF, Draft.Formula.sat]
  | [f], hf, φ, h => by
    simp only [conj] at h
    intro v i
    have := (hf φ h) v i
    simp only [EF.filterOfList, EF.foldConj, List.foldl_nil]
    exact this
  | f :: g :: fs, hf, φ, h => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have h1 := hf.1 a ha
    have h2 := frel_conj hf.2 b hb
    intro v i
    simp only [EF.filterOfList] at h2 ⊢
    rw [conjF_cons]
    simp only [Draft.Formula.sat]
    exact ⟨fun hp hs => ⟨(h1 v i).1 hp hs.1, (h2 v i).1 hp hs.2⟩,
      fun hp hs => ⟨(h1 v i).2 hp hs.1, (h2 v i).2 hp hs.2⟩⟩

omit hC in
theorem frel_disj {σ : Draft.Str S.voc} {pos : Bool} :
    ∀ {fs : List Efc.Enf.TF},
    List.Forall (fun f => ∀ φ, formula (S := S) N f = some φ → FRel (M := M) σ pos φ (EF.filterOf f)) fs →
    ∀ φ, disj (S := S) N fs = some φ → FRel (M := M) σ pos φ (EF.foldConj (EF.filterOfList fs) false EF.FE.or)
  | [], _, φ, h => by
    simp only [disj, Option.some.injEq] at h; subst h
    intro v i; simp [EF.filterOfList, EF.foldConj, feF, Draft.Formula.sat]
  | [f], hf, φ, h => by
    simp only [disj] at h
    intro v i
    have := (hf φ h) v i
    simp only [EF.filterOfList, EF.foldConj, List.foldl_nil]
    exact this
  | f :: g :: fs, hf, φ, h => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have h1 := hf.1 a ha
    have h2 := frel_disj hf.2 b hb
    intro v i
    simp only [EF.filterOfList] at h2 ⊢
    rw [disjF_cons]
    simp only [UFormula.or, Draft.Formula.sat]
    constructor
    · intro hp hs
      by_contra hn
      exact hs ⟨fun ha' => hn (.inl ((h1 v i).1 hp ha')),
        fun hb' => hn (.inr ((h2 v i).1 hp hb'))⟩
    · intro hp hs ⟨na, nb⟩
      rcases hs with hs | hs
      · exact na ((h1 v i).2 hp hs)
      · exact nb ((h2 v i).2 hp hs)

section main
variable {σ : Draft.Str S.voc} (hσ : CmpOk M N σ)
include hσ

theorem frel_top (pos : Bool) : FRel (M := M) σ pos .top (.bool true) := fun _ _ =>
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

theorem frel_bot (pos : Bool) : FRel (M := M) σ pos UFormula.bot (.bool false) := fun _ _ =>
  ⟨fun _ h => h, fun _ h => h⟩

theorem frel_iff {pos : Bool} {φ : UFormula S.voc} {e : EF.FE}
    (h : ∀ v i, φ.sat σ v i ↔ (feF M e).sat σ v i) : FRel (M := M) σ pos φ e := fun v i =>
  ⟨fun _ hs => (h v i).1 hs, fun _ hs => (h v i).2 hs⟩

open Efc.Enf in
mutual
theorem filterOf_good : ∀ (pos : Bool) (f : TF), EF.filterWeaker pos f = true →
    ∀ φ, formula (S := S) N f = some φ → FRel (M := M) σ pos φ (EF.filterOf f)
  | pos, .mk g u, hw, φ, hφ => by
    simp only [EF.filterWeaker] at hw
    simp only [formula] at hφ
    exact filterOfForm_good pos g hw φ hφ

theorem filterOfForm_good : ∀ (pos : Bool) (g : Form TVar Unit), EF.filterWeakerForm pos g = true →
    ∀ φ, form (S := S) N g = some φ → FRel (M := M) σ pos φ (EF.filterOfForm g)
  | pos, .TT, _, φ, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ; exact frel_top hC hσ pos
  | pos, .FF, _, φ, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ; exact frel_bot hC hσ pos
  | pos, .eqConst t c, _, φ, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ
    simp only [EF.filterOfForm]
    split
    · rename_i l op r hr
      exact frel_iff hC hσ fun v i => ((hσ.relop t c l op r hr v i).symm)
    · apply frel_iff hC hσ
      intro v i
      simp only [feF]
      rw [teT_term hC]
      exact (hσ.eq _ _ v i).symm.trans (by simp only [teT, hC.val])
  | pos, .pred e ts, _, φ, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ
    apply frel_iff hC hσ; intro v i
    simp only [EF.filterOfForm, feF, hC.rel, teTs_map hC]
  | pos, .pred' e ts _, _, φ, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ
    apply frel_iff hC hσ; intro v i
    simp only [EF.filterOfForm, feF, hC.rel, teTs_map hC]
  | pos, .neg f, hw, φ, hφ => by
    simp only [EF.filterWeakerForm] at hw
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨a, ha, rfl⟩ := hφ
    have h := filterOf_good (!pos) f hw a ha
    intro v i
    simp only [EF.filterOfForm, feF, Draft.Formula.sat]
    cases pos
    · exact ⟨(fun h' => by cases h'), fun _ h1 h2 => h1 ((h v i).1 rfl h2)⟩
    · exact ⟨fun _ h1 h2 => h1 ((h v i).2 rfl h2), (fun h' => by cases h')⟩
  | pos, .and _ gs, hw, φ, hφ => by
    simp only [EF.filterWeakerForm] at hw
    simp only [form] at hφ
    exact frel_conj (filterOfList_good pos gs hw) φ hφ
  | pos, .or _ gs, hw, φ, hφ => by
    simp only [EF.filterWeakerForm] at hw
    simp only [form] at hφ
    exact frel_disj (filterOfList_good pos gs hw) φ hφ
  | pos, .imp _ f g, hw, φ, hφ => by
    simp only [EF.filterWeakerForm, Bool.and_eq_true] at hw
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨a, ha, b, hb, rfl⟩ := hφ
    have h1 := filterOf_good (!pos) f hw.1 a ha
    have h2 := filterOf_good pos g hw.2 b hb
    intro v i
    simp only [EF.filterOfForm, feF, UFormula.imp, UFormula.or, Draft.Formula.sat]
    cases pos
    · refine ⟨(fun h' => by cases h'), fun _ hs ⟨ha', hnb⟩ => hs ⟨fun hna => hna ((h1 v i).1 rfl ha'), ?_⟩⟩
      intro hb'; exact hnb ((h2 v i).2 rfl hb')
    · refine ⟨fun _ hs ⟨hna, hnb⟩ => hs ⟨?_, fun hb' => hnb ((h2 v i).1 rfl hb')⟩, (fun h' => by cases h')⟩
      exact (h1 v i).2 rfl (not_not.1 hna)
  | pos, .eventually I f, hw, φ, hφ => by
    simp only [EF.filterWeakerForm, Bool.and_eq_true, Bool.not_eq_true'] at hw
    obtain ⟨rfl, hw⟩ := hw
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨J, hJ, a, ha, rfl⟩ := hφ
    have h := filterOf_good false f hw a ha
    intro v i
    refine ⟨(fun h' => by cases h'), fun _ hs => ?_⟩
    simp only [EF.filterOfForm] at hs
    split at hs
    · rename_i hz
      exact ⟨i, le_rfl, by rw [Nat.sub_self]; exact interval_zero hz hJ, (h v i).2 rfl hs,
        fun k h1 h2 => absurd h2 (by omega)⟩
    · exact absurd trivial hs
  | pos, .next I f, hw, φ, hφ => by
    simp only [EF.filterWeakerForm, Bool.not_eq_true'] at hw; subst hw
    intro v i
    exact ⟨(fun h' => by cases h'), fun _ hs => absurd trivial hs⟩
  | pos, .label _ f, hw, φ, hφ => by
    simp only [EF.filterWeakerForm] at hw
    simp only [form] at hφ
    exact filterOf_good pos f hw φ hφ
  | pos, .exists _ _, hw, _, _ => by simp [EF.filterWeakerForm] at hw
  | pos, .forall _ _, hw, _, _ => by simp [EF.filterWeakerForm] at hw
  | pos, .flet .., hw, _, _ => by simp [EF.filterWeakerForm] at hw
  | pos, .flet' .., hw, _, _ => by simp [EF.filterWeakerForm] at hw
  | pos, .since .., hw, φ, _ => by
    simp only [EF.filterWeakerForm] at hw; subst hw
    intro v i; exact ⟨fun _ _ => trivial, (fun h' => by cases h')⟩
  | pos, .until .., hw, φ, _ => by
    simp only [EF.filterWeakerForm] at hw; subst hw
    intro v i; exact ⟨fun _ _ => trivial, (fun h' => by cases h')⟩
  | pos, .prev .., hw, φ, _ => by
    simp only [EF.filterWeakerForm] at hw; subst hw
    intro v i; exact ⟨fun _ _ => trivial, (fun h' => by cases h')⟩
  | pos, .once .., hw, φ, _ => by
    simp only [EF.filterWeakerForm] at hw; subst hw
    intro v i; exact ⟨fun _ _ => trivial, (fun h' => by cases h')⟩
  | pos, .historically .., hw, φ, _ => by
    simp only [EF.filterWeakerForm] at hw; subst hw
    intro v i; exact ⟨fun _ _ => trivial, (fun h' => by cases h')⟩
  | pos, .always .., hw, φ, _ => by
    simp only [EF.filterWeakerForm] at hw; subst hw
    intro v i; exact ⟨fun _ _ => trivial, (fun h' => by cases h')⟩
  | pos, .agg .., hw, φ, _ => by
    simp only [EF.filterWeakerForm] at hw; subst hw
    intro v i; exact ⟨fun _ _ => trivial, (fun h' => by cases h')⟩
  | pos, .top .., hw, φ, _ => by
    simp only [EF.filterWeakerForm] at hw; subst hw
    intro v i; exact ⟨fun _ _ => trivial, (fun h' => by cases h')⟩
  | pos, .type .., hw, φ, _ => by
    simp only [EF.filterWeakerForm] at hw; subst hw
    intro v i; exact ⟨fun _ _ => trivial, (fun h' => by cases h')⟩

theorem filterOfList_good : ∀ (pos : Bool) (gs : List TF), EF.filterWeakerList pos gs = true →
    List.Forall (fun f => ∀ φ, formula (S := S) N f = some φ → FRel (M := M) σ pos φ (EF.filterOf f)) gs
  | _, [], _ => trivial
  | pos, [g], hw => by
    simp only [EF.filterWeakerList, Bool.and_true] at hw
    exact filterOf_good pos g hw
  | pos, g :: g' :: gs, hw => by
    simp only [EF.filterWeakerList, Bool.and_eq_true] at hw
    exact ⟨filterOf_good pos g hw.1, filterOfList_good pos (g' :: gs) (by simpa [EF.filterWeakerList] using hw.2)⟩
end

/-- **A trigger's filter implies its translation**, when `filterWeaker` accepts it. -/
theorem filterOf_weaker {f : Efc.Enf.TF} (hw : EF.filterWeaker true f = true) {φ : UFormula S.voc}
    (hφ : formula N f = some φ) (v : S.voc.𝕍 → S.voc.𝔻) (i : ℕ) (hs : φ.sat σ v i) :
    (feF M (EF.filterOf f)).sat σ v i :=
  ((filterOf_good hC hσ true f hw φ hφ) v i).1 rfl hs

end main

end EnfflashVerified
