/-
  **`Clean`, from the compiler's check `cleanOk`.** A formula whose bound variables are each
  bound once and occur only where they are bound (`UniqU`) is `Clean` in any context that
  binds none of them (`uniq_clean`). The compiler checks the property on its formulas (`uniqF`,
  comparing names), and a formula that passes has a translation with it (`formula_uniq`), when
  variables of different names have different numbers.
-/
import Proof.Front.QuantFv
import Proof.Logic.Rw

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Efc

set_option linter.unusedSectionVars false

section logic
variable {Voc : Vocabulary}

/-- The variables bound by `∃` in `φ`, outside aggregations and lets. -/
def bvU : UFormula Voc → Set Voc.𝕍
  | .ex x φ => {x} ∪ bvU φ
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ => bvU φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => bvU φ ∪ bvU ψ
  | _ => ∅

/-- `φ` binds no variable that `ψ` has. -/
def Sep (φ ψ : UFormula Voc) : Prop := ∀ y ∈ bvU φ, y ∉ ψ.fv ∧ y ∉ bvU ψ

/-- Every bound variable is bound once and occurs only where it is bound. -/
def UniqU : UFormula Voc → Prop
  | .ex x φ => x ∉ bvU φ ∧ UniqU φ
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ => UniqU φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => UniqU φ ∧ UniqU ψ ∧ Sep φ ψ ∧ Sep ψ φ
  | _ => True

theorem uniq_fv : ∀ (φ : UFormula Voc), UniqU φ → ∀ y ∈ bvU φ, y ∉ φ.fv
  | .ex x φ, ⟨hx, hu⟩, y, hy, hf => by
    simp only [bvU, Set.mem_union, Set.mem_singleton_iff] at hy
    simp only [Formula.fv, Set.mem_sdiff, Set.mem_singleton_iff] at hf
    rcases hy with rfl | hy
    · exact hf.2 rfl
    · exact uniq_fv φ hu y hy hf.1
  | .neg φ, hu, y, hy, hf | .next _ φ, hu, y, hy, hf | .prev _ φ, hu, y, hy, hf | .note _ φ, hu, y, hy, hf =>
    uniq_fv φ hu y hy hf
  | .and φ ψ, ⟨h1, h2, s1, s2⟩, y, hy, hf | .since _ φ ψ, ⟨h1, h2, s1, s2⟩, y, hy, hf
  | .«until» _ φ ψ, ⟨h1, h2, s1, s2⟩, y, hy, hf => by
    simp only [Formula.fv, Set.mem_union] at hf
    rcases hy with hy | hy <;> rcases hf with hf | hf
    · exact uniq_fv φ h1 y hy hf
    · exact (s1 y hy).1 hf
    · exact (s2 y hy).1 hf
    · exact uniq_fv ψ h2 y hy hf
  | .top, _, y, hy, _ | .pred _ _, _, y, hy, _ | .letin _ _ _ _, _, y, hy, _
  | .agg _ _ _ _ _, _, y, hy, _ | .eq _ _, _, y, hy, _ => hy

/-- **A formula with unique bound variables is `Clean` where none of them is bound.** -/
theorem uniq_clean : ∀ (φ : UFormula Voc) {G : Set Voc.𝕍}, UniqU φ → (∀ y ∈ bvU φ, y ∉ G) → Logic.Clean φ G
  | .ex x φ, G, ⟨hx, hu⟩, hG => by
    refine ⟨hG x (.inl rfl), uniq_clean φ hu fun y hy hm => ?_⟩
    simp only [Set.mem_union, Set.mem_singleton_iff] at hm
    rcases hm with (hm | rfl) | hm
    · exact hG y (.inr hy) hm
    · exact hx hy
    · exact uniq_fv φ hu y hy hm
  | .neg φ, G, hu, hG | .next _ φ, G, hu, hG | .prev _ φ, G, hu, hG =>
    uniq_clean φ hu fun y hy hm => by
      rcases hm with hm | hm
      · exact hG y hy hm
      · exact uniq_fv φ hu y hy hm
  | .and φ ψ, G, ⟨h1, h2, s1, s2⟩, hG | .since _ φ ψ, G, ⟨h1, h2, s1, s2⟩, hG
  | .«until» _ φ ψ, G, ⟨h1, h2, s1, s2⟩, hG => by
    refine ⟨uniq_clean φ h1 fun y hy hm => ?_, uniq_clean ψ h2 fun y hy hm => ?_⟩
    · rcases hm with (hm | hm) | hm
      · exact hG y (.inl hy) hm
      · exact uniq_fv φ h1 y hy hm
      · exact (s1 y hy).1 hm
    · rcases hm with (hm | hm) | hm
      · exact hG y (.inr hy) hm
      · exact (s2 y hy).1 hm
      · exact uniq_fv ψ h2 y hy hm
  | .top, _, _, _ | .pred _ _, _, _, _ | .letin _ _ _ _, _, _, _ | .agg _ _ _ _ _, _, _, _
  | .eq _ _, _, _, _ => trivial
  | .note _ φ, _, hu, hG => uniq_clean φ hu hG

end logic

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [VarLike ν] [LawfulBEq ν] {N : Names ν V}

theorem apartV_iff {a b : List ν} :
    apartV a b = true ↔ ∀ x ∈ a, ∀ y ∈ b, VarLike.ident y ≠ VarLike.ident x := by
  simp [apartV, List.all_eq_true, List.any_eq_true]

theorem mem_fvs {x : ν} : ∀ {fs : List (F ν Unit)}, x ∈ fvs fs ↔ ∃ g ∈ fs, x ∈ fv g
  | [] => by simp [fvs]
  | f :: fs => by simp [fvs, mem_fvs]

theorem mem_bvFs {x : ν} : ∀ {fs : List (F ν Unit)}, x ∈ bvFs fs ↔ ∃ g ∈ fs, x ∈ bvF g
  | [] => by simp [bvFs]
  | f :: fs => by simp [bvFs, mem_bvFs]

mutual
theorem bvF_all : ∀ (f : F ν Unit), ∀ x ∈ bvF f, x ∈ F.allVars f
  | .mk f _, x, hx => by rw [bvF] at hx; rw [F.allVars]; exact bvForm_all f x hx
theorem bvForm_all : ∀ (f : Form ν Unit), ∀ x ∈ bvForm f, x ∈ Form.allVars f
  | .exists y f, x, hx | .forall y f, x, hx => by
    rw [bvForm, List.mem_cons] at hx; rw [Form.allVars, List.mem_cons]
    exact hx.imp id (bvF_all f x)
  | .neg f, x, hx | .prev _ f, x, hx | .once _ f, x, hx | .historically _ f, x, hx | .eventually _ f, x, hx
  | .always _ f, x, hx | .next _ f, x, hx | .type f _, x, hx | .label _ f, x, hx => by
    rw [bvForm] at hx; rw [Form.allVars]; exact bvF_all f x hx
  | .and _ fs, x, hx | .or _ fs, x, hx => by
    rw [bvForm] at hx; rw [Form.allVars]; exact bvFs_all fs x hx
  | .imp _ f g, x, hx | .since _ _ f g, x, hx | .until _ _ f g, x, hx => by
    rw [bvForm, List.mem_append] at hx; rw [Form.allVars, List.mem_append]
    exact hx.imp (bvF_all f x) (bvF_all g x)
  | .TT, x, hx | .FF, x, hx | .eqConst .., x, hx | .pred .., x, hx | .pred' .., x, hx | .flet .., x, hx
  | .flet' .., x, hx | .agg .., x, hx | .top .., x, hx => by simp [bvForm] at hx
theorem bvFs_all : ∀ (fs : List (F ν Unit)), ∀ x ∈ bvFs fs, x ∈ F.allVarsL fs
  | [], x, hx => by simp [bvFs] at hx
  | f :: fs, x, hx => by
    rw [bvFs, List.mem_append] at hx; rw [F.allVarsL, List.mem_append]
    exact hx.imp (bvF_all f x) (bvFs_all fs x)
end

theorem allVarsL_of {g : F ν Unit} : ∀ {fs : List (F ν Unit)}, g ∈ fs → ∀ x ∈ F.allVars g, x ∈ F.allVarsL fs
  | f :: fs, hg, x, hx => by
    rw [F.allVarsL, List.mem_append]
    rcases List.mem_cons.1 hg with rfl | hg
    · exact .inl hx
    · exact .inr (allVarsL_of hg x hx)

variable {X : Set ν} (hdi : ∀ x ∈ X, ∀ y ∈ X, N.var x = N.var y → VarLike.ident x = VarLike.ident y)
include hdi

theorem apart_inV {a b : List ν} (haX : ∀ x ∈ a, x ∈ X) (hbX : ∀ x ∈ b, x ∈ X) (h : apartV a b = true) {y}
    (ha : InV N a y) (hb : InV N b y) : False := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨x', hx', e⟩ := hb
  exact apartV_iff.1 h x hx x' hx' (hdi _ (haX x hx) _ (hbX x' hx') e.symm).symm

theorem sep_of {φ ψ : UFormula S.voc} {A B : List ν} (hAX : ∀ x ∈ A, x ∈ X) (hBX : ∀ x ∈ B, x ∈ X)
    (hb : ∀ y ∈ bvU φ, InV N A y)
    (hf : ∀ y ∈ ψ.fv, InV N B y) (hbb : ∀ y ∈ bvU ψ, InV N B y) (h : apartV A B = true) : Sep φ ψ :=
  fun y hy => ⟨fun hm => apart_inV hdi hAX hBX h (hb y hy) (hf y hm),
    fun hm => apart_inV hdi hAX hBX h (hb y hy) (hbb y hm)⟩

omit hdi in
theorem fvbv_X {g : F ν Unit} (hgX : ∀ x ∈ F.allVars g, x ∈ X) : ∀ x ∈ fv g ++ bvF g, x ∈ X := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hgX x (fv_allVars g x hx)
  · exact hgX x (bvF_all g x hx)

variable (hid : ∀ x y : ν, VarLike.ident x = VarLike.ident y → N.var x = N.var y)
include hid

/-- `sepF f g` gives `Sep` both ways for their translations. -/
theorem sepF_sep {f g : F ν Unit} (hfX : ∀ x ∈ F.allVars f, x ∈ X) (hgX : ∀ x ∈ F.allVars g, x ∈ X)
    (h : sepF f g = true) {φ ψ : UFormula S.voc}
    (hφ : formula N f = some φ) (hψ : formula N g = some ψ)
    (bφ : ∀ y ∈ bvU φ, InV N (bvF f) y) (bψ : ∀ y ∈ bvU ψ, InV N (bvF g) y) : Sep φ ψ ∧ Sep ψ φ := by
  simp only [sepF, Bool.and_eq_true] at h
  exact ⟨sep_of hdi (fun x hx => hfX x (bvF_all f x hx)) (fvbv_X hgX) bφ (fun y hy => inV_mono (fun x hx => List.mem_append_left _ hx) (formula_efv hid g hψ y hy))
      (fun y hy => inV_mono (fun x hx => List.mem_append_right _ hx) (bψ y hy)) h.1,
    sep_of hdi (fun x hx => hgX x (bvF_all g x hx)) (fvbv_X hfX) bψ (fun y hy => inV_mono (fun x hx => List.mem_append_left _ hx) (formula_efv hid f hφ y hy))
      (fun y hy => inV_mono (fun x hx => List.mem_append_right _ hx) (bφ y hy)) h.2⟩

/-- `f` against the conjunction or disjunction of `fs`, separated from each of them. -/
theorem sep_list {f : F ν Unit} {fs : List (F ν Unit)} (hfX : ∀ x ∈ F.allVars f, x ∈ X)
    (hfsX : ∀ x ∈ F.allVarsL fs, x ∈ X) (h : fs.all (sepF f) = true) {φ ψ : UFormula S.voc}
    (hφ : formula N f = some φ) (bφ : ∀ y ∈ bvU φ, InV N (bvF f) y)
    (hfv : ∀ y ∈ ψ.fv, InV N (fvs fs) y) (bψ : ∀ y ∈ bvU ψ, InV N (bvFs fs) y) : Sep φ ψ ∧ Sep ψ φ := by
  have hall := List.all_eq_true.1 h
  have hs : ∀ g ∈ fs, apartV (bvF f) (fv g ++ bvF g) = true ∧ apartV (bvF g) (fv f ++ bvF f) = true :=
    fun g hg => by have := hall g hg; simpa [sepF] using this
  have hbf : ∀ x ∈ bvF f, x ∈ X := fun x hx => hfX x (bvF_all f x hx)
  have hgX : ∀ g ∈ fs, ∀ x ∈ fv g ++ bvF g, x ∈ X := fun g hg => fvbv_X fun x hx => hfsX x (allVarsL_of hg x hx)
  have hgb : ∀ g ∈ fs, ∀ x ∈ bvF g, x ∈ X := fun g hg x hx => hfsX x (allVarsL_of hg x (bvF_all g x hx))
  refine ⟨fun y hy => ⟨fun hm => ?_, fun hm => ?_⟩, fun y hy => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := hfv y hm
    obtain ⟨g, hg, hxg⟩ := mem_fvs.1 hx
    exact apart_inV hdi hbf (hgX g hg) (hs g hg).1 (bφ y hy) ⟨x, List.mem_append_left _ hxg, e⟩
  · obtain ⟨x, hx, e⟩ := bψ y hm
    obtain ⟨g, hg, hxg⟩ := mem_bvFs.1 hx
    exact apart_inV hdi hbf (hgX g hg) (hs g hg).1 (bφ y hy) ⟨x, List.mem_append_right _ hxg, e⟩
  · obtain ⟨x, hx, e⟩ := bψ y hy
    obtain ⟨g, hg, hxg⟩ := mem_bvFs.1 hx
    exact apart_inV hdi (hgb g hg) (fvbv_X hfX) (hs g hg).2 ⟨x, hxg, e⟩
      (inV_mono (fun x hx => List.mem_append_left _ hx) (formula_efv hid f hφ y hm))
  · obtain ⟨x, hx, e⟩ := bψ y hy
    obtain ⟨g, hg, hxg⟩ := mem_bvFs.1 hx
    exact apart_inV hdi (hgb g hg) (fvbv_X hfX) (hs g hg).2 ⟨x, hxg, e⟩ (inV_mono (fun x hx => List.mem_append_right _ hx) (bφ y hm))

mutual
theorem formula_uniq : ∀ (f : F ν Unit) {φ : UFormula S.voc}, (∀ x ∈ F.allVars f, x ∈ X) → uniqF f = true →
    formula N f = some φ → UniqU φ ∧ ∀ y ∈ bvU φ, InV N (bvF f) y
  | .mk f _, φ, hX, hu, h => by rw [bvF]; rw [uniqF] at hu; exact form_uniq f hX hu h

theorem form_uniq : ∀ (f : Form ν Unit) {φ : UFormula S.voc}, (∀ x ∈ Form.allVars f, x ∈ X) →
    uniqForm f = true → form N f = some φ →
    UniqU φ ∧ ∀ y ∈ bvU φ, InV N (bvForm f) y
  | .TT, φ, _, _, h => by simp only [form, Option.some.injEq] at h; subst h; exact ⟨trivial, fun y hy => hy.elim⟩
  | .FF, φ, _, _, h => by
    simp only [form, Option.some.injEq] at h; subst h; exact ⟨trivial, fun y hy => hy.elim⟩
  | .eqConst t d, φ, _, _, h => by
    simp only [form, Option.some.injEq] at h; subst h; exact ⟨trivial, fun y hy => hy.elim⟩
  | .pred e ts, φ, _, _, h | .pred' e ts _, φ, _, _, h => by
    simp only [form, Option.some.injEq] at h; subst h; exact ⟨trivial, fun y hy => hy.elim⟩
  | .flet e _ ps a b, φ, _, _, h | .flet' e _ ps a b, φ, _, _, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h; exact ⟨trivial, fun y hy => hy.elim⟩
  | .agg yv op t gs a, φ, _, _, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h; exact ⟨trivial, fun y hy => hy.elim⟩
  | .top ys op ts gs a, φ, _, _, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h; exact ⟨trivial, fun y hy => hy.elim⟩
  | .neg a, φ, hX, hu, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    rw [uniqForm] at hu; rw [bvForm]
    obtain ⟨u, b⟩ := formula_uniq a hX hu hx
    exact ⟨u, b⟩
  | .and _ fs, φ, hX, hu, h => by
    rw [uniqForm] at hu; rw [bvForm]; exact conj_uniq fs hX hu h
  | .or _ fs, φ, hX, hu, h => by
    rw [uniqForm] at hu; rw [bvForm]; exact disj_uniq fs hX hu h
  | .imp _ a b, φ, hX, hu, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [uniqForm, Bool.and_eq_true] at hu
    obtain ⟨⟨ua, ub⟩, hs⟩ := hu
    obtain ⟨u1, b1⟩ := formula_uniq a (fun x hx => hX x (List.mem_append_left _ hx)) ua hx
    obtain ⟨u2, b2⟩ := formula_uniq b (fun x hx => hX x (List.mem_append_right _ hx)) ub hz
    obtain ⟨s1, s2⟩ := sepF_sep hdi hid (fun x hx => hX x (List.mem_append_left _ hx)) (fun x hx => hX x (List.mem_append_right _ hx)) hs hx hz b1 b2
    refine ⟨⟨u1, u2, fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩
    · simpa [Formula.fv, bvU] using s1 y hy
    · simpa [Formula.fv, bvU] using s2 y hy
    · rw [bvForm]
      rcases hy with hy | hy
      · exact inV_mono (fun x hx => List.mem_append_left _ hx) (b1 y hy)
      · exact inV_mono (fun x hx => List.mem_append_right _ hx) (b2 y hy)
  | .since _ i a b, φ, hX, hu, h | .until _ i a b, φ, hX, hu, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [uniqForm, Bool.and_eq_true] at hu
    obtain ⟨⟨ua, ub⟩, hs⟩ := hu
    obtain ⟨u1, b1⟩ := formula_uniq a (fun x hx => hX x (List.mem_append_left _ hx)) ua hx
    obtain ⟨u2, b2⟩ := formula_uniq b (fun x hx => hX x (List.mem_append_right _ hx)) ub hz
    obtain ⟨s1, s2⟩ := sepF_sep hdi hid (fun x hx => hX x (List.mem_append_left _ hx)) (fun x hx => hX x (List.mem_append_right _ hx)) hs hx hz b1 b2
    refine ⟨⟨u1, u2, s1, s2⟩, fun y hy => ?_⟩
    rw [bvForm]
    rcases hy with hy | hy
    · exact inV_mono (fun x hx => List.mem_append_left _ hx) (b1 y hy)
    · exact inV_mono (fun x hx => List.mem_append_right _ hx) (b2 y hy)
  | .exists xv a, φ, hX, hu, h | .forall xv a, φ, hX, hu, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [uniqForm, Bool.and_eq_true] at hu
    have hXa : ∀ z ∈ F.allVars a, z ∈ X := fun z hz => hX z (List.mem_cons_of_mem _ hz)
    obtain ⟨u, b⟩ := formula_uniq a hXa hu.2 hx
    have hn : N.var xv ∉ bvU x := fun hm => apart_inV hdi
      (fun z hz => by rw [List.mem_singleton] at hz; subst hz; exact hX _ List.mem_cons_self)
      (fun z hz => hXa z (bvF_all a z hz)) hu.1 ⟨xv, List.mem_singleton_self _, rfl⟩ (b _ hm)
    refine ⟨⟨hn, u⟩, fun y hy => ?_⟩
    rw [bvForm]
    simp only [UFormula.all, bvU, Set.mem_union, Set.mem_singleton_iff] at hy
    rcases hy with rfl | hy
    · exact ⟨xv, List.mem_cons_self, rfl⟩
    · exact inV_mono (fun x hx => List.mem_cons_of_mem _ hx) (b y hy)
  | .prev i a, φ, hX, hu, h | .next i a, φ, hX, hu, h | .once i a, φ, hX, hu, h
  | .eventually i a, φ, hX, hu, h | .historically i a, φ, hX, hu, h | .always i a, φ, hX, hu, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    rw [uniqForm] at hu; rw [bvForm]
    obtain ⟨u, b⟩ := formula_uniq a hX hu hx
    refine ⟨?_, fun y hy => b y ?_⟩
    · simp [UFormula.once, UFormula.historically, UFormula.alwaysI, UFormula.eventually, UniqU, Sep,
        bvU, Formula.fv, u]
    · simpa [UFormula.once, UFormula.historically, UFormula.alwaysI, UFormula.eventually, bvU] using hy
  | .type a _, φ, hX, hu, h | .label _ a, φ, hX, hu, h => by
    simp only [form] at h
    rw [uniqForm] at hu; rw [bvForm]
    exact formula_uniq a hX hu h

theorem conj_uniq : ∀ (fs : List (F ν Unit)) {φ : UFormula S.voc}, (∀ x ∈ F.allVarsL fs, x ∈ X) →
    uniqFs fs = true → conj N fs = some φ →
    UniqU φ ∧ ∀ y ∈ bvU φ, InV N (bvFs fs) y
  | [], φ, _, _, h => by simp only [conj, Option.some.injEq] at h; subst h; exact ⟨trivial, fun y hy => hy.elim⟩
  | [f], φ, hX, hu, h => by
    simp only [uniqFs, Bool.and_eq_true] at hu
    obtain ⟨u, b⟩ := formula_uniq f (fun x hx => hX x (List.mem_append_left _ hx)) hu.1.1 h
    exact ⟨u, fun y hy => inV_mono (fun x hx => by simp only [bvFs, List.append_nil]; exact hx) (b y hy)⟩
  | f :: g :: fs, φ, hX, hu, h => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    have hu' := hu
    simp only [uniqFs, Bool.and_eq_true] at hu'
    obtain ⟨⟨u1, -⟩, -⟩ := hu'
    have hr : uniqFs (g :: fs) = true := by
      simp only [uniqFs, Bool.and_eq_true] at hu ⊢; exact hu.1.2
    have hall : (g :: fs).all (sepF f) = true := by
      simp only [uniqFs, Bool.and_eq_true] at hu; exact hu.2
    obtain ⟨u, b⟩ := formula_uniq f (fun x hx => hX x (List.mem_append_left _ hx)) u1 hx
    obtain ⟨ur, br⟩ := conj_uniq (g :: fs) (fun x hx => hX x (List.mem_append_right _ hx)) hr hz
    obtain ⟨s1, s2⟩ := sep_list hdi hid (fun x hx => hX x (List.mem_append_left _ hx)) (fun x hx => hX x (List.mem_append_right _ hx)) hall hx b (conj_efv hid (g :: fs) hz) br
    refine ⟨⟨u, ur, s1, s2⟩, fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact inV_mono (fun x hx => by rw [bvFs]; exact List.mem_append_left _ hx) (b y hy)
    · exact inV_mono (fun x hx => by rw [bvFs]; exact List.mem_append_right _ hx) (br y hy)

theorem disj_uniq : ∀ (fs : List (F ν Unit)) {φ : UFormula S.voc}, (∀ x ∈ F.allVarsL fs, x ∈ X) →
    uniqFs fs = true → disj N fs = some φ →
    UniqU φ ∧ ∀ y ∈ bvU φ, InV N (bvFs fs) y
  | [], φ, _, _, h => by
    simp only [disj, Option.some.injEq] at h; subst h; exact ⟨trivial, fun y hy => hy.elim⟩
  | [f], φ, hX, hu, h => by
    simp only [uniqFs, Bool.and_eq_true] at hu
    obtain ⟨u, b⟩ := formula_uniq f (fun x hx => hX x (List.mem_append_left _ hx)) hu.1.1 h
    exact ⟨u, fun y hy => inV_mono (fun x hx => by simp only [bvFs, List.append_nil]; exact hx) (b y hy)⟩
  | f :: g :: fs, φ, hX, hu, h => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    have hu' := hu
    simp only [uniqFs, Bool.and_eq_true] at hu'
    obtain ⟨⟨u1, -⟩, -⟩ := hu'
    have hr : uniqFs (g :: fs) = true := by
      simp only [uniqFs, Bool.and_eq_true] at hu ⊢; exact hu.1.2
    have hall : (g :: fs).all (sepF f) = true := by
      simp only [uniqFs, Bool.and_eq_true] at hu; exact hu.2
    obtain ⟨u, b⟩ := formula_uniq f (fun x hx => hX x (List.mem_append_left _ hx)) u1 hx
    obtain ⟨ur, br⟩ := disj_uniq (g :: fs) (fun x hx => hX x (List.mem_append_right _ hx)) hr hz
    obtain ⟨s1, s2⟩ := sep_list hdi hid (fun x hx => hX x (List.mem_append_left _ hx)) (fun x hx => hX x (List.mem_append_right _ hx)) hall hx b (disj_efv hid (g :: fs) hz) br
    refine ⟨⟨u, ur, fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩
    · simpa [Formula.fv, bvU] using s1 y hy
    · simpa [Formula.fv, bvU] using s2 y hy
    · rcases hy with hy | hy
      · exact inV_mono (fun x hx => by rw [bvFs]; exact List.mem_append_left _ hx) (b y hy)
      · exact inV_mono (fun x hx => by rw [bvFs]; exact List.mem_append_right _ hx) (br y hy)
end

end EnfflashVerified.Front
