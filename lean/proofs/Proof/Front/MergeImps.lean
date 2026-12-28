/-
  **Merging nested implications keeps the meaning** (`formula_mergeImps`), so the first pass does, merged or not
  (`firstPass_sem`, `firstPass_items`, `firstPass_vars`).
-/
import Proof.Front.FixSince
import Proof.Front.First

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V}

section
variable {ν : Type} [Efc.VarLike ν] {N : Names ν V}

/-- `∨`, on equivalent parts. -/
theorem Equiv.or {a b a' b' : UFormula S.voc} (h : Equiv a a') (h' : Equiv b b') :
    Equiv (UFormula.or a b) (UFormula.or a' b') := (h.neg.and h'.neg).neg

theorem disj_cons {f : Efc.G ν} {fs : List (Efc.G ν)} {a b : UFormula S.voc} (hf : formula N f = some a)
    (h : ∃ ψ, disj N fs = some ψ ∧ Equiv b ψ) : ∃ ψ, disj N (f :: fs) = some ψ ∧ Equiv (UFormula.or a b) ψ := by
  obtain ⟨ψ, hψ, e⟩ := h
  cases fs with
  | nil =>
    simp only [disj, Option.some.injEq] at hψ; subst hψ
    refine ⟨a, by simp only [disj, hf], (Equiv.or (Equiv.refl a) e).trans ⟨?_, fun σ v i => ?_⟩⟩
    · simp only [UFormula.or, UFormula.bot, Formula.fv, Set.union_empty]
    · simp only [UFormula.or, UFormula.bot, Formula.sat]; tauto
  | cons g gs => exact ⟨_, by simp only [disj, hf, hψ]; rfl, Equiv.or (Equiv.refl a) e⟩

theorem disj_append : ∀ {xs ys : List (Efc.G ν)} {a b : UFormula S.voc}, disj N xs = some a →
    (∃ ψ, disj N ys = some ψ ∧ Equiv b ψ) → ∃ ψ, disj N (xs ++ ys) = some ψ ∧ Equiv (UFormula.or a b) ψ
  | [], ys, a, b, ha, ⟨ψ, hψ, e⟩ => by
    simp only [disj, Option.some.injEq] at ha; subst ha
    refine ⟨ψ, hψ, Equiv.trans ⟨?_, fun σ v i => ?_⟩ e⟩
    · simp only [UFormula.or, UFormula.bot, Formula.fv, Set.empty_union]
    · simp only [UFormula.or, UFormula.bot, Formula.sat]; tauto
  | [f], ys, a, b, ha, hb => disj_cons (by simpa only [disj] using ha) hb
  | f :: g :: fs, ys, a, b, ha, hb => by
    simp only [disj, Option.bind_eq_bind] at ha
    obtain ⟨x, hx, ha⟩ := bind_some ha
    obtain ⟨z, hz, ha⟩ := bind_some ha
    simp only [Option.some.injEq] at ha; subst ha
    obtain ⟨ψ, hψ, e⟩ := disj_cons hx (disj_append (xs := g :: fs) hz hb)
    refine ⟨ψ, hψ, Equiv.trans ⟨?_, fun σ v i => ?_⟩ e⟩
    · simp only [UFormula.or, Formula.fv, Set.union_assoc]
    · simp only [UFormula.or, Formula.sat]; tauto

theorem formula_alts {h : Efc.G ν} {φ : UFormula S.voc} (hh : formula N h = some φ) :
    ∃ ψ, disj N (Efc.alts h) = some ψ ∧ Equiv φ ψ := by
  unfold Efc.alts
  split
  · rename_i b c _
    simp only [formula, form, Option.bind_eq_bind] at hh
    obtain ⟨x, hx, hh⟩ := bind_some hh
    obtain ⟨z, hz, hh⟩ := bind_some hh
    simp only [Option.some.injEq] at hh; subst hh
    refine ⟨_, by simp only [form, disj, formula, hx, hz]; rfl, ?_, fun σ v i => ?_⟩
    · simp only [UFormula.or, UFormula.imp, Formula.fv]
    · simp only [UFormula.or, UFormula.imp, Formula.sat]; tauto
  · exact ⟨φ, by simpa only [formula, form] using hh, Equiv.refl _⟩
  · exact ⟨φ, by simpa only [disj] using hh, Equiv.refl _⟩

theorem formula_negAlts {g : Efc.G ν} {φ : UFormula S.voc} (hg : formula N g = some φ) :
    ∃ ψ, disj N (Efc.negAlts g) = some ψ ∧ Equiv (.neg φ) ψ := by
  unfold Efc.negAlts
  split
  · simp only [formula, form, Option.bind_eq_bind] at hg
    obtain ⟨x, hx, hg⟩ := bind_some hg
    simp only [Option.some.injEq] at hg; subst hg
    obtain ⟨ψ, hψ, e⟩ := formula_alts hx
    exact ⟨ψ, hψ, (neg_neg x).trans e⟩
  · exact ⟨_, by simp only [disj, formula, form, hg]; rfl, Equiv.refl _⟩

theorem disj_alts : ∀ {fs : List (Efc.G ν)} {φ : UFormula S.voc}, disj N fs = some φ →
    ∃ ψ, disj N (fs.flatMap Efc.alts) = some ψ ∧ Equiv φ ψ
  | [], φ, h => ⟨φ, h, Equiv.refl _⟩
  | [f], φ, h => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact formula_alts (by simpa only [disj] using h)
  | f :: g :: fs, φ, h => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_alts hx
    obtain ⟨ψ, hψ, e⟩ := disj_append hx' (disj_alts (fs := g :: fs) hz)
    exact ⟨ψ, by rw [List.flatMap_cons]; exact hψ, (Equiv.or ex (Equiv.refl _)).trans e⟩

theorem conj_negAlts : ∀ {fs : List (Efc.G ν)} {φ : UFormula S.voc}, conj N fs = some φ →
    ∃ ψ, disj N (fs.flatMap Efc.negAlts) = some ψ ∧ Equiv (.neg φ) ψ
  | [], φ, h => by
    simp only [conj, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, Equiv.refl _⟩
  | [f], φ, h => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact formula_negAlts (by simpa only [conj] using h)
  | f :: g :: fs, φ, h => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_negAlts hx
    obtain ⟨ψ, hψ, e⟩ := disj_append hx' (conj_negAlts (fs := g :: fs) hz)
    refine ⟨ψ, by rw [List.flatMap_cons]; exact hψ, Equiv.trans ⟨?_, fun σ v i => ?_⟩ ((Equiv.or ex (Equiv.refl _)).trans e)⟩
    · simp only [UFormula.or, Formula.fv]
    · simp only [UFormula.or, Formula.sat]; tauto

theorem form_mergeImp {g h : Efc.G ν} {a b : UFormula S.voc} (hg : formula N g = some a) (hh : formula N h = some b) :
    ∃ ψ, form N (Efc.mergeImp g h) = some ψ ∧ Equiv (.neg (.and a (.neg b))) ψ := by
  unfold Efc.mergeImp
  split
  · rename_i b' c cs hc
    obtain ⟨ψ, hψ, e⟩ := disj_cons (f := .mk (.neg g) ()) (a := .neg a) (by simp only [formula, form, hg]; rfl)
      (formula_alts hh)
    refine ⟨ψ, by rw [hc] at hψ; simpa only [form] using hψ, Equiv.trans ⟨?_, fun σ v i => ?_⟩ e⟩
    · simp only [UFormula.or, Formula.fv]
    · simp only [UFormula.or, Formula.sat]; tauto
  · exact ⟨_, by simp only [form, hg, hh]; rfl, Equiv.refl _⟩

theorem form_mergeNeg {g : Efc.G ν} {a : UFormula S.voc} (hg : formula N g = some a) :
    ∃ ψ, form N (Efc.mergeNeg g) = some ψ ∧ Equiv (.neg a) ψ := by
  unfold Efc.mergeNeg
  split
  · split
    · obtain ⟨ψ, hψ, e⟩ := conj_negAlts (by simpa only [formula, form] using hg)
      exact ⟨ψ, by simpa only [form] using hψ, e⟩
    · exact ⟨_, by simp only [form, hg]; rfl, Equiv.refl _⟩
  · exact ⟨_, by simp only [form, hg]; rfl, Equiv.refl _⟩

/-- `eq` is equality, if it occurs in `L`. -/
def EqOk (S : EnfflashCore.Sem V) (N : Names ν V) (L : List Item) : Prop :=
  .use (.fn "eq") ∈ L → ∀ a b, S.fhat (N.fn "eq") [a, b] = N.dom (.int 1) ↔ a = b

theorem form_addEq {t : Efc.Term ν} {d : Efc.Dom} (hq : EqOk S N ((Efc.Term.uses t).map .use)) {φ : UFormula S.voc}
    (h : form N (.eqConst t d) = some φ) : ∃ ψ, form N (Efc.addEq t d) = some ψ ∧ Equiv φ ψ := by
  unfold Efc.addEq
  split
  case h_5 => exact ⟨φ, h, Equiv.refl _⟩
  all_goals
    have hq := hq (by simp [Efc.Term.uses])
    simp only [form, Option.some.injEq] at h; subst h
    refine ⟨_, by simp only [form, conj, formula]; rfl, ?_, fun σ v i => ?_⟩
    · ext z; simp [Formula.fv, term, terms, Term.vars]
    · simp only [Formula.sat, term, terms, Term.eval, List.map_cons, List.map_nil]
      exact ⟨fun h => ⟨by first | exact (hq _ _).1 h | exact ((hq _ _).1 h).symm, h⟩, fun h => h.2⟩

mutual
theorem form_mergeImps : ∀ (f : Efc.Form ν Unit) (hq : EqOk S N (itemsF f)) {φ : UFormula S.voc}, form N f = some φ →
    ∃ ψ, form N (Efc.mergeImpsF f) = some ψ ∧ Equiv φ ψ
  | .TT, hq, φ, h | .FF, hq, φ, h | .pred _ _, hq, φ, h | .pred' _ _ _, hq, φ, h
  | .flet' _ _ _ _ _, hq, φ, h => by
    simp only [Efc.mergeImpsF]; exact ⟨φ, h, Equiv.refl _⟩
  | .eqConst t d, hq, φ, h => by simp only [Efc.mergeImpsF]; exact form_addEq (by simpa only [itemsF] using hq) h
  | .flet r e vs a b, hq, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps a (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hx
    obtain ⟨z', hz', ez⟩ := formula_mergeImps b (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hz
    exact ⟨_, by simp only [Efc.mergeImpsF, form, hx', hz']; rfl, Equiv.letin _ _ ex ez⟩
  | .agg y op t gs a, hq, φ, h | .top y op t gs a, hq, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps a (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hx
    exact ⟨_, by simp only [Efc.mergeImpsF, form, hx']; rfl, Equiv.agg _ _ _ _ ex⟩
  | .neg a, hq, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps a (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hx
    obtain ⟨ψ, hψ, e⟩ := form_mergeNeg hx'
    exact ⟨ψ, by simp only [Efc.mergeImpsF]; exact hψ, ex.neg.trans e⟩
  | .and sd fs, hq, φ, h => by
    simp only [form] at h
    obtain ⟨x', hx', ex⟩ := conj_mergeImps fs (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) h
    exact ⟨x', by simp only [Efc.mergeImpsF, form]; exact hx', ex⟩
  | .or sd fs, hq, φ, h => by
    simp only [form] at h
    obtain ⟨x', hx', ex⟩ := disj_mergeImps fs (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) h
    cases sd with
    | N =>
      obtain ⟨ψ, hψ, e⟩ := disj_alts hx'
      exact ⟨ψ, by simp only [Efc.mergeImpsF, form]; exact hψ, ex.trans e⟩
    | L | R | LR => exact ⟨x', by simp only [Efc.mergeImpsF, form]; exact hx', ex⟩
  | .imp sd a b, hq, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps a (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hx
    obtain ⟨z', hz', ez⟩ := formula_mergeImps b (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hz
    have e := (Equiv.and ex ez.neg).neg
    cases sd with
    | N =>
      obtain ⟨ψ, hψ, e'⟩ := form_mergeImp hx' hz'
      exact ⟨ψ, by simp only [Efc.mergeImpsF]; exact hψ, e.trans e'⟩
    | L | R | LR => exact ⟨_, by simp only [Efc.mergeImpsF, form, hx', hz']; rfl, e⟩
  | .exists y a, hq, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps a (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hx
    exact ⟨_, by simp only [Efc.mergeImpsF, form, hx']; rfl, Equiv.ex _ ex⟩
  | .forall y a, hq, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps a (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hx
    exact ⟨_, by simp only [Efc.mergeImpsF, form, hx']; rfl, (Equiv.ex _ ex.neg).neg⟩
  | .prev i a, hq, φ, h | .next i a, hq, φ, h | .once i a, hq, φ, h | .eventually i a, hq, φ, h
  | .historically i a, hq, φ, h | .always i a, hq, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps a (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hx
    refine ⟨_, by simp only [Efc.mergeImpsF, form, hx', hI]; rfl, ?_⟩
    first
      | exact Equiv.prev _ ex
      | exact Equiv.next _ ex
      | exact Equiv.since _ (Equiv.refl _) ex
      | exact Equiv.until _ (Equiv.refl _) ex
      | exact (Equiv.since _ (Equiv.refl _) ex.neg).neg
      | exact (Equiv.until _ (Equiv.refl _) ex.neg).neg
  | .until sd i a b, hq, φ, h | .since sd i a b, hq, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps a (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hx
    obtain ⟨z', hz', ez⟩ := formula_mergeImps b (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hz
    refine ⟨_, by simp only [Efc.mergeImpsF, form, hx', hz', hI]; rfl, ?_⟩
    first
      | exact Equiv.until _ ex ez
      | exact Equiv.since _ ex ez
  | .type a ty, hq, φ, h | .label ty a, hq, φ, h => by
    simp only [form] at h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps a (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) h
    exact ⟨x', by simp only [Efc.mergeImpsF, form]; exact hx', ex⟩

theorem formula_mergeImps : ∀ (f : Efc.G ν) (hq : EqOk S N (items f)) {φ : UFormula S.voc}, formula N f = some φ →
    ∃ ψ, formula N (Efc.mergeImps f) = some ψ ∧ Equiv φ ψ
  | .mk f (), hq, φ, h => by
    obtain ⟨ψ, hψ, e⟩ := form_mergeImps f (fun hm => hq (by simpa only [items] using hm)) h
    exact ⟨ψ, by simp only [Efc.mergeImps, formula]; exact hψ, e⟩

theorem conj_mergeImps : ∀ (fs : List (Efc.G ν)) (hq : EqOk S N (itemsL fs)) {φ : UFormula S.voc}, conj N fs = some φ →
    ∃ ψ, conj N (Efc.mergeImpsL fs) = some ψ ∧ Equiv φ ψ
  | [], hq, φ, h => by simp only [conj, Option.some.injEq] at h; subst h; exact ⟨_, rfl, Equiv.refl _⟩
  | [f], hq, φ, h => by
    obtain ⟨x', hx', ex⟩ := formula_mergeImps f (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) h
    exact ⟨x', by simp only [Efc.mergeImpsL, conj]; exact hx', ex⟩
  | f :: g :: fs, hq, φ, h => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps f (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hx
    obtain ⟨z', hz', ez⟩ := conj_mergeImps (g :: fs) (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hz
    refine ⟨_, ?_, Equiv.and ex ez⟩
    simp only [Efc.mergeImpsL] at hz' ⊢
    simp only [conj, hx', hz']; rfl

theorem disj_mergeImps : ∀ (fs : List (Efc.G ν)) (hq : EqOk S N (itemsL fs)) {φ : UFormula S.voc}, disj N fs = some φ →
    ∃ ψ, disj N (Efc.mergeImpsL fs) = some ψ ∧ Equiv φ ψ
  | [], hq, φ, h => by simp only [disj, Option.some.injEq] at h; subst h; exact ⟨_, rfl, Equiv.refl _⟩
  | [f], hq, φ, h => by
    obtain ⟨x', hx', ex⟩ := formula_mergeImps f (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) h
    exact ⟨x', by simp only [Efc.mergeImpsL, disj]; exact hx', ex⟩
  | f :: g :: fs, hq, φ, h => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_mergeImps f (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hx
    obtain ⟨z', hz', ez⟩ := disj_mergeImps (g :: fs) (fun hm => hq (by simp only [itemsF, itemsL, List.mem_append, List.mem_cons] at hm ⊢; tauto)) hz
    refine ⟨_, ?_, (Equiv.and ex.neg ez.neg).neg⟩
    simp only [Efc.mergeImpsL] at hz' ⊢
    simp only [disj, hx', hz']; rfl
end
end

/-! ### The first pass -/

variable {N : Names String V}

theorem firstOk_parts {f g : Formula} (h : firstOk f g = true) : items f ⊆ items g ∧ F.allVars g ⊆ F.allVars f := by
  simp only [firstOk, Bool.and_eq_true] at h
  exact ⟨fun i hi => List.mem_eraseDups.1 (of_decide_eq_true (List.all_eq_true.1 h.1.2 i hi)),
    fun i hi => List.mem_eraseDups.1 (of_decide_eq_true (List.all_eq_true.1 h.2 i hi))⟩

theorem firstPass_sem {f : Formula} (merge : Bool)
    (hinj : ∀ x ∈ F.allVars f, ∀ y ∈ F.allVars f, N.var x = N.var y → x = y)
    (hN : DomOk (liftN N)) (hq : EqOk S N (items f)) {φ : UFormula S.voc} (h : formula N f = some φ) :
    ∃ φ', formula N (firstPass merge f) = some φ' ∧ φ'.fv ⊆ φ.fv ∧ ∀ σ v i, φ'.sat σ v i ↔ φ.sat σ v i := by
  unfold firstPass
  dsimp only
  split
  · rename_i hc
    have hv := (firstOk_parts (Bool.and_eq_true _ _ ▸ hc).2).2
    obtain ⟨ψ, hψ, e⟩ := formula_mergeImps f hq h
    obtain ⟨φ', h', hfv, hs⟩ := simpFirst_sem (fun x hx y hy => hinj x (hv hx) y (hv hy)) hN hψ
    exact ⟨φ', h', e.1 ▸ hfv, fun σ v i => (hs σ v i).trans (e.2 σ v i).symm⟩
  · exact simpFirst_sem hinj hN h

theorem firstPass_items (merge : Bool) (f : Formula) : items f ⊆ items (firstPass merge f) := by
  unfold firstPass
  dsimp only
  split
  · rename_i hc
    exact fun _ h => simpFirst_items _ ((firstOk_parts (Bool.and_eq_true _ _ ▸ hc).2).1 h)
  · exact simpFirst_items f

theorem firstPass_vars (merge : Bool) (f : Formula) : F.allVars (firstPass merge f) ⊆ F.allVars f := by
  unfold firstPass
  dsimp only
  split
  · rename_i hc
    exact fun _ h => (firstOk_parts (Bool.and_eq_true _ _ ▸ hc).2).2 (simpFirst_vars _ h)
  · exact simpFirst_vars f

end EnfflashVerified.Front
