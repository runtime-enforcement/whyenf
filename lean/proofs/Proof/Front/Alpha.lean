/-
  **α-equivalence keeps the meaning** (`alpha_sat`): formulas that differ by the names of their
  bound variables (`Alpha env`, under the binders `env`, innermost first) have the same models
  under valuations that agree on the variables `env` relates (`VRel`). A let's definition is
  related under its parameters only; an aggregation's terms and body under a pairing of the
  variables of its scope (`Alpha.agg`), in which its group variables are related too.
-/
import Proof.Logic.LetChain
import Proof.Front.Equiv

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Classical

variable {Voc : Vocabulary}

/-- `x` stands for `y` under the binders `env`. -/
def VarRel : List (Voc.𝕍 × Voc.𝕍) → Voc.𝕍 → Voc.𝕍 → Prop
  | [], x, y => x = y
  | (a, b) :: env, x, y => (x = a ∧ y = b) ∨ (x ≠ a ∧ y ≠ b ∧ VarRel env x y)

def VRel (env : List (Voc.𝕍 × Voc.𝕍)) (v w : Voc.𝕍 → Voc.𝔻) : Prop := ∀ x y, VarRel env x y → v x = w y

theorem vrel_upd {env : List (Voc.𝕍 × Voc.𝕍)} {v w : Voc.𝕍 → Voc.𝔻} (h : VRel env v w) (a b : Voc.𝕍)
    (d : Voc.𝔻) : VRel ((a, b) :: env) (Function.update v a d) (Function.update w b d) := by
  intro x y hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, hy, h'⟩
  · simp
  · simp only [Function.update_of_ne hx, Function.update_of_ne hy]; exact h x y h'

mutual
inductive TRel (env : List (Voc.𝕍 × Voc.𝕍)) : Term Voc.toNames → Term Voc.toNames → Prop
  | var {x y : Voc.𝕍} : VarRel env x y → TRel env (.var x) (.var y)
  | const (c : Voc.𝕂) : TRel env (.const c) (.const c)
  | app (f : Voc.𝔽) {ts ts' : List (Term Voc.toNames)} : TRels env ts ts' → TRel env (.app f ts) (.app f ts')
inductive TRels (env : List (Voc.𝕍 × Voc.𝕍)) : List (Term Voc.toNames) → List (Term Voc.toNames) → Prop
  | nil : TRels env [] []
  | cons {t t' : Term Voc.toNames} {ts ts' : List (Term Voc.toNames)} : TRel env t t' → TRels env ts ts' →
      TRels env (t :: ts) (t' :: ts')
end

mutual
theorem trel_eval {env : List (Voc.𝕍 × Voc.𝕍)} {v w : Voc.𝕍 → Voc.𝔻} (hv : VRel env v w) :
    ∀ {t t' : Term Voc.toNames}, TRel env t t' → Term.eval Voc v t = Term.eval Voc w t'
  | _, _, .var h => by simp only [Term.eval]; exact hv _ _ h
  | _, _, .const _ => by simp only [Term.eval]
  | _, _, .app f h => by simp only [Term.eval, trels_eval hv h]
theorem trels_eval {env : List (Voc.𝕍 × Voc.𝕍)} {v w : Voc.𝕍 → Voc.𝔻} (hv : VRel env v w) :
    ∀ {ts ts' : List (Term Voc.toNames)}, TRels env ts ts' → ts.map (Term.eval Voc v) = ts'.map (Term.eval Voc w)
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [List.map_cons, trel_eval hv h, trels_eval hv hs]
end

mutual
theorem trel_vars {env : List (Voc.𝕍 × Voc.𝕍)} :
    ∀ {t t' : Term Voc.toNames}, TRel env t t' → ∀ y ∈ t'.vars Voc, ∃ x ∈ t.vars Voc, VarRel env x y
  | _, _, .var h, y, hy => by
    simp only [Term.vars, Set.mem_singleton_iff] at hy; subst hy; exact ⟨_, by simp [Term.vars], h⟩
  | _, _, .const _, y, hy => by simp [Term.vars] at hy
  | _, _, .app f h, y, hy => by
    simp only [Term.vars, Set.mem_setOf_eq] at hy ⊢
    obtain ⟨t, ht, hy⟩ := hy
    obtain ⟨x, ⟨u, hu, hx⟩, hr⟩ := trels_vars h y ⟨t, ht, hy⟩
    exact ⟨x, ⟨u, hu, hx⟩, hr⟩
theorem trels_vars {env : List (Voc.𝕍 × Voc.𝕍)} :
    ∀ {ts ts' : List (Term Voc.toNames)}, TRels env ts ts' → ∀ y, (∃ t ∈ ts', y ∈ t.vars Voc) →
      ∃ x, (∃ t ∈ ts, x ∈ t.vars Voc) ∧ VarRel env x y
  | _, _, .nil, y, hy => by simp at hy
  | _, _, .cons h hs, y, hy => by
    obtain ⟨t, ht, hy⟩ := hy
    rcases List.mem_cons.1 ht with rfl | ht
    · obtain ⟨x, hx, hr⟩ := trel_vars h y hy; exact ⟨x, ⟨_, List.mem_cons_self, hx⟩, hr⟩
    · obtain ⟨x, ⟨u, hu, hx⟩, hr⟩ := trels_vars hs y ⟨t, ht, hy⟩
      exact ⟨x, ⟨u, List.mem_cons_of_mem _ hu, hx⟩, hr⟩
end

/-- **α-equivalence**, without aggregations. -/
inductive Alpha : List (Voc.𝕍 × Voc.𝕍) → UFormula Voc → UFormula Voc → Prop
  | top (env) : Alpha env .top .top
  | eq (env) {t t' : Term Voc.toNames} (c : Voc.𝕂) : TRel env t t' → Alpha env (.eq t c) (.eq t' c)
  | pred (env) (e : Voc.ℰ) {ts ts' : List (Term Voc.toNames)} : TRels env ts ts' → Alpha env (.pred e ts) (.pred e ts')
  | neg {env φ ψ} : Alpha env φ ψ → Alpha env (.neg φ) (.neg ψ)
  | and {env φ ψ φ' ψ'} : Alpha env φ ψ → Alpha env φ' ψ' → Alpha env (.and φ φ') (.and ψ ψ')
  | ex {env φ ψ} (x y : Voc.𝕍) : Alpha ((x, y) :: env) φ ψ → Alpha env (.ex x φ) (.ex y ψ)
  | next {env φ ψ} (I : Interval) : Alpha env φ ψ → Alpha env (.next I φ) (.next I ψ)
  | prev {env φ ψ} (I : Interval) : Alpha env φ ψ → Alpha env (.prev I φ) (.prev I ψ)
  | since {env φ ψ φ' ψ'} (I : Interval) : Alpha env φ ψ → Alpha env φ' ψ' →
      Alpha env (.since I φ φ') (.since I ψ ψ')
  | «until» {env φ ψ φ' ψ'} (I : Interval) : Alpha env φ ψ → Alpha env φ' ψ' →
      Alpha env (.«until» I φ φ') (.«until» I ψ ψ')
  | letin {env φ φ' ψ ψ'} (e : Voc.ℰ) (xs ys : List Voc.𝕍) : xs.Nodup → ys.Nodup →
      xs.length = ys.length → Alpha (xs.zip ys) φ φ' → Alpha env ψ ψ' →
      Alpha env (.letin e xs φ ψ) (.letin e ys φ' ψ')
  | agg {env} {ys ys' : List Voc.𝕍} (ω : Voc.Ω) {ss ss' : List (Term Voc.toNames)} {gs gs' : List Voc.𝕍}
      {φ φ' : UFormula Voc} (xs xs' : List Voc.𝕍) : xs.Nodup → xs'.Nodup → xs.length = xs'.length →
      List.Forall₂ (VarRel env) ys ys' → List.Forall₂ (VarRel env) gs gs' →
      List.Forall₂ (VarRel (xs.zip xs')) gs gs' → TRels (xs.zip xs') ss ss' → Alpha (xs.zip xs') φ φ' →
      Alpha env (.agg ys ω ss gs φ) (.agg ys' ω ss' gs' φ')

theorem varRel_swap : ∀ {env : List (Voc.𝕍 × Voc.𝕍)} {x y : Voc.𝕍},
    VarRel env x y → VarRel (env.map Prod.swap) y x
  | [], x, y, h => h.symm
  | (a, b) :: env, x, y, h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h2, h1⟩
    · exact .inr ⟨h2, h1, varRel_swap h3⟩

theorem zip_swap {xs ys : List Voc.𝕍} : (xs.zip ys).map Prod.swap = ys.zip xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih => cases ys with
    | nil => simp
    | cons b ys => simp [ih]

/-- For a valuation `v'`, one `w'` that `VRel (zip xs ys)` relates to it, with `ys ↦ xs`. -/
theorem zip_val : ∀ (xs ys : List Voc.𝕍), xs.Nodup → ys.Nodup → xs.length = ys.length →
    ∀ v' : Voc.𝕍 → Voc.𝔻, ∃ w' : Voc.𝕍 → Voc.𝔻, VRel (xs.zip ys) v' w' ∧ ys.map w' = xs.map v'
  | [], [], _, _, _, v' => ⟨v', fun x y h => by cases h; rfl, rfl⟩
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a :: xs, b :: ys, hx, hy, hl, v' => by
    obtain ⟨w0, hw0, hm⟩ := zip_val xs ys (List.nodup_cons.1 hx).2 (List.nodup_cons.1 hy).2
      (by simpa using hl) v'
    refine ⟨Function.update w0 b (v' a), fun x y h => ?_, ?_⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
      · simp
      · rw [Function.update_of_ne h2]; exact hw0 x y h3
    · have hb : b ∉ ys := (List.nodup_cons.1 hy).1
      simp only [List.map_cons, Function.update_self, List.cons.injEq, true_and]
      rw [← hm]
      exact List.map_congr_left fun y hy' => Function.update_of_ne (fun h => by subst h; exact hb hy') _ _

mutual
theorem trel_symm {env : List (Voc.𝕍 × Voc.𝕍)} :
    ∀ {t t' : Term Voc.toNames}, TRel env t t' → TRel (env.map Prod.swap) t' t
  | _, _, .var h => .var (varRel_swap h)
  | _, _, .const c => .const c
  | _, _, .app f h => .app f (trels_symm h)
theorem trels_symm {env : List (Voc.𝕍 × Voc.𝕍)} :
    ∀ {ts ts' : List (Term Voc.toNames)}, TRels env ts ts' → TRels (env.map Prod.swap) ts' ts
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (trel_symm h) (trels_symm hs)
end

theorem forall2_swap {env : List (Voc.𝕍 × Voc.𝕍)} : ∀ {l1 l2 : List Voc.𝕍},
    List.Forall₂ (VarRel env) l1 l2 → List.Forall₂ (VarRel (env.map Prod.swap)) l2 l1
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (varRel_swap h) (forall2_swap hs)

theorem forall2_mem_right {R : Voc.𝕍 → Voc.𝕍 → Prop} : ∀ {l1 l2 : List Voc.𝕍},
    List.Forall₂ R l1 l2 → ∀ y ∈ l2, ∃ x ∈ l1, R x y
  | _, _, .nil, y, hy => by cases hy
  | _, _, .cons h hs, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, hr⟩ := forall2_mem_right hs y hy; exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

theorem forall2_map {env : List (Voc.𝕍 × Voc.𝕍)} {v w : Voc.𝕍 → Voc.𝔻} (hv : VRel env v w) :
    ∀ {l1 l2 : List Voc.𝕍}, List.Forall₂ (VarRel env) l1 l2 → l1.map v = l2.map w
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [List.map_cons, hv _ _ h, forall2_map hv hs]

/-- `VarRel` relates a variable to one variable at most. -/
theorem varRel_func : ∀ {env : List (Voc.𝕍 × Voc.𝕍)} {x y y' : Voc.𝕍},
    VarRel env x y → VarRel env x y' → y = y'
  | [], _, _, _, h, h' => h.symm.trans h'
  | (a, b) :: env, x, y, y', h, h' => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, -, h3⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', -, h3'⟩
    · exact h2.trans h2'.symm
    · exact absurd h1 h1'
    · exact absurd h1' h1
    · exact varRel_func h3 h3'

theorem swap_swap (env : List (Voc.𝕍 × Voc.𝕍)) : (env.map Prod.swap).map Prod.swap = env := by
  simp

theorem alpha_symm : ∀ {env : List (Voc.𝕍 × Voc.𝕍)} {φ ψ : UFormula Voc}, Alpha env φ ψ →
    Alpha (env.map Prod.swap) ψ φ
  | _, _, _, .top _ => .top _
  | _, _, _, .eq _ c h => .eq _ c (trel_symm h)
  | _, _, _, .pred _ e h => .pred _ e (trels_symm h)
  | _, _, _, .neg h => .neg (alpha_symm h)
  | _, _, _, .and h h' => .and (alpha_symm h) (alpha_symm h')
  | _, _, _, .ex a b h => .ex b a (by simpa using alpha_symm h)
  | _, _, _, .next I h => .next I (alpha_symm h)
  | _, _, _, .prev I h => .prev I (alpha_symm h)
  | _, _, _, .since I h h' => .since I (alpha_symm h) (alpha_symm h')
  | _, _, _, .«until» I h h' => .«until» I (alpha_symm h) (alpha_symm h')
  | _, _, _, .letin e xs ys hx hy hl h h' =>
    .letin e ys xs hy hx hl.symm (by have := alpha_symm h; rwa [zip_swap] at this) (alpha_symm h')
  | _, _, _, .agg ω xs xs' hx hx' hl hy hg hg' hs h =>
    .agg ω xs' xs hx' hx hl.symm (forall2_swap hy) (forall2_swap hg)
      (by have := forall2_swap hg'; rwa [zip_swap] at this)
      (by have := trels_symm hs; rwa [zip_swap] at this)
      (by have := alpha_symm h; rwa [zip_swap] at this)

/-- The free variables of the second formula stand for some of the first. -/
theorem alpha_fv : ∀ {env : List (Voc.𝕍 × Voc.𝕍)} {φ ψ : UFormula Voc}, Alpha env φ ψ →
    ∀ y ∈ ψ.fv, ∃ x ∈ φ.fv, VarRel env x y
  | _, _, _, .top _, y, hy => by simp [Formula.fv] at hy
  | _, _, _, .eq _ _ h, y, hy => trel_vars h y hy
  | _, _, _, .pred _ _ h, y, hy => trels_vars h y hy
  | _, _, _, .neg h, y, hy => alpha_fv h y hy
  | _, _, _, .next _ h, y, hy | _, _, _, .prev _ h, y, hy => alpha_fv h y hy
  | _, _, _, .and h h', y, hy | _, _, _, .since _ h h', y, hy | _, _, _, .«until» _ h h', y, hy => by
    simp only [Formula.fv, Set.mem_union] at hy ⊢
    rcases hy with hy | hy
    · obtain ⟨x, hx, hr⟩ := alpha_fv h y hy; exact ⟨x, .inl hx, hr⟩
    · obtain ⟨x, hx, hr⟩ := alpha_fv h' y hy; exact ⟨x, .inr hx, hr⟩
  | _, _, _, .ex a b h, y, hy => by
    simp only [Formula.fv, Set.mem_sdiff, Set.mem_singleton_iff] at hy ⊢
    obtain ⟨x, hx, hr⟩ := alpha_fv h y hy.1
    rcases hr with ⟨-, h2⟩ | ⟨h1, -, h3⟩
    · exact absurd h2 hy.2
    · exact ⟨x, ⟨hx, h1⟩, h3⟩
  | _, _, _, .letin _ _ _ _ _ _ _ h', y, hy => alpha_fv h' y hy
  | _, _, _, .agg _ _ _ _ _ _ hy hg _ _ _, y, hy' => by
    simp only [Formula.fv, Set.mem_union, Set.mem_setOf_eq] at hy' ⊢
    rcases hy' with h | h
    · obtain ⟨x, hx, hr⟩ := forall2_mem_right hg y h; exact ⟨x, .inl hx, hr⟩
    · obtain ⟨x, hx, hr⟩ := forall2_mem_right hy y h; exact ⟨x, .inr hx, hr⟩

/-- The free variables of the first formula stand for some of the second. -/
theorem alpha_fv' {env : List (Voc.𝕍 × Voc.𝕍)} {φ ψ : UFormula Voc} (h : Alpha env φ ψ) :
    ∀ x ∈ φ.fv, ∃ y ∈ ψ.fv, VarRel env x y := fun x hx => by
  obtain ⟨y, hy, hr⟩ := alpha_fv (alpha_symm h) x hx
  have := varRel_swap hr; rw [swap_swap] at this
  exact ⟨y, hy, this⟩

/-- A variable of the first formula and the one it stands for: both are free, or neither is. -/
theorem alpha_fv_iff {env : List (Voc.𝕍 × Voc.𝕍)} {φ ψ : UFormula Voc} (h : Alpha env φ ψ) {x y : Voc.𝕍}
    (hr : VarRel env x y) : x ∈ φ.fv ↔ y ∈ ψ.fv := by
  constructor
  · intro hx
    obtain ⟨y', hy', hr'⟩ := alpha_fv' h x hx
    exact varRel_func hr' hr ▸ hy'
  · intro hy
    obtain ⟨x', hx', hr'⟩ := alpha_fv h y hy
    exact varRel_func (varRel_swap hr') (varRel_swap hr) ▸ hx'

/-- A bijection between two sets carries the finiteness and the multiset of images. -/
theorem bij_multiset {α β X : Type} {A : Set α} {B : Set β} (F : α → β) (hFA : ∀ a ∈ A, F a ∈ B)
    (hsurj : ∀ b ∈ B, ∃ a ∈ A, F a = b) (hinj : Set.InjOn F A) (g : α → X) (g' : β → X)
    (hg : ∀ a ∈ A, g' (F a) = g a) (P : Multiset X → Prop) :
    (A.Nonempty ∧ ∃ h : A.Finite, P (h.toFinset.val.map g)) ↔
      (B.Nonempty ∧ ∃ h : B.Finite, P (h.toFinset.val.map g')) := by
  have hB : B = F '' A := Set.ext fun b => ⟨fun hb => by
    obtain ⟨a, ha, rfl⟩ := hsurj b hb; exact ⟨a, ha, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact hFA a ha⟩
  subst hB
  have key : ∀ (hA : A.Finite) (hB : (F '' A).Finite),
      hB.toFinset.val.map g' = hA.toFinset.val.map g := by
    intro hA hB
    have : hB.toFinset = hA.toFinset.image F := by ext b; simp
    rw [this, Finset.image_val_of_injOn (by simpa using hinj), Multiset.map_map]
    exact Multiset.map_congr rfl fun a ha => hg a (by simpa using ha)
  constructor
  · rintro ⟨hne, hA, hP⟩
    exact ⟨hne.image F, hA.image F, by rw [key hA]; exact hP⟩
  · rintro ⟨hne, hB, hP⟩
    have hA : A.Finite := Set.Finite.of_finite_image hB hinj
    exact ⟨Set.image_nonempty.1 hne, hA, by rw [← key hA hB]; exact hP⟩

/-- **α-equivalent formulas have the same models** under related valuations. -/
theorem alpha_sat : ∀ {env : List (Voc.𝕍 × Voc.𝕍)} {φ ψ : UFormula Voc}, Alpha env φ ψ →
    ∀ (σ : Str Voc) (v w : Voc.𝕍 → Voc.𝔻) (i : ℕ), VRel env v w → (φ.sat σ v i ↔ ψ.sat σ w i)
  | _, _, _, .top _, σ, v, w, i, _ => Iff.rfl
  | _, _, _, .eq _ c h, σ, v, w, i, hv => by simp only [Formula.sat, trel_eval hv h]
  | _, _, _, .pred _ e h, σ, v, w, i, hv => by simp only [Formula.sat, trels_eval hv h]
  | _, _, _, .neg h, σ, v, w, i, hv => not_congr (alpha_sat h σ v w i hv)
  | _, _, _, .and h h', σ, v, w, i, hv => and_congr (alpha_sat h σ v w i hv) (alpha_sat h' σ v w i hv)
  | _, _, _, .ex a b h, σ, v, w, i, hv =>
    exists_congr fun d => alpha_sat h σ _ _ i (vrel_upd hv a b d)
  | _, _, _, .next I h, σ, v, w, i, hv => and_congr (alpha_sat h σ v w _ hv) Iff.rfl
  | _, _, _, .prev I h, σ, v, w, i, hv => and_congr Iff.rfl (and_congr (alpha_sat h σ v w _ hv) Iff.rfl)
  | _, _, _, .since I h h', σ, v, w, i, hv => by
    simp only [Formula.sat]
    exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (alpha_sat h' σ v w j hv) (forall_congr' fun k => imp_congr_right fun _ =>
        imp_congr_right fun _ => alpha_sat h σ v w k hv)))
  | _, _, _, .«until» I h h', σ, v, w, i, hv => by
    simp only [Formula.sat]
    exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (alpha_sat h' σ v w j hv) (forall_congr' fun k => imp_congr_right fun _ =>
        imp_congr_right fun _ => alpha_sat h σ v w k hv)))
  | _, _, _, @Alpha.letin _ _ φ φ' _ _ e xs ys hx hy hl h h', σ, v, w, i, hv => by
    simp only [Formula.sat]
    have hs : ∀ j, {ev : Voc.ℰ × List Voc.𝔻 | ∃ v', ev = (e, xs.map v') ∧ φ.sat σ v' j} =
        {ev | ∃ v', ev = (e, ys.map v') ∧ φ'.sat σ v' j} := by
      intro j; ext ev
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨v', hm, hsat⟩
        obtain ⟨w', hvw, hm'⟩ := zip_val xs ys hx hy hl v'
        exact ⟨w', by rw [hm, hm'], (alpha_sat h σ v' w' j hvw).1 hsat⟩
      · rintro ⟨w', hm, hsat⟩
        obtain ⟨v', hwv, hm'⟩ := zip_val ys xs hy hx hl.symm w'
        have hvw : VRel (xs.zip ys) v' w' := fun x y hr => by
          have := varRel_swap hr; rw [zip_swap] at this; exact (hwv y x this).symm
        exact ⟨v', by rw [hm, hm'], (alpha_sat h σ v' w' j hvw).2 hsat⟩
    simp only [hs]; exact alpha_sat h' _ v w i hv
  | _, _, _, @Alpha.agg _ env ys ys' ω ss ss' gs gs' φ φ' xs xs' hx hx' hl hy hg hg' hs h, σ, v, w, i, hv => by
    simp only [Formula.sat]
    have hsym : Alpha (xs'.zip xs) φ' φ := by have := alpha_symm h; rwa [zip_swap] at this
    have hgs : (∀ x ∈ gs, x ∈ φ.fv) ↔ (∀ x ∈ gs', x ∈ φ'.fv) := by
      constructor
      · intro H y hy'
        obtain ⟨x, hx1, hr⟩ := forall2_mem_right hg' y hy'
        exact (alpha_fv_iff h hr).1 (H x hx1)
      · intro H x hx1
        obtain ⟨y, hy', hr⟩ := forall2_mem_right (forall2_swap hg') x hx1
        have hr' := varRel_swap hr; rw [swap_swap] at hr'
        exact (alpha_fv_iff h hr').2 (H y hy')
    have hts : (∀ t ∈ ss, t.vars Voc ⊆ φ.fv) ↔ (∀ t ∈ ss', t.vars Voc ⊆ φ'.fv) := by
      constructor
      · intro H t ht y hy'
        obtain ⟨x, ⟨u, hu, hx1⟩, hr⟩ := trels_vars hs y ⟨t, ht, hy'⟩
        exact (alpha_fv_iff h hr).1 (H u hu hx1)
      · intro H t ht x hx1
        obtain ⟨y, ⟨u, hu, hy'⟩, hr⟩ := trels_vars (trels_symm hs) x ⟨t, ht, hx1⟩
        have hr' := varRel_swap hr; rw [swap_swap] at hr'
        exact (alpha_fv_iff h hr').2 (H u hu hy')
    rw [hgs, hts]
    refine and_congr_right fun hgs' => and_congr_right fun hts' => ?_
    have hgs1 := hgs.2 hgs'; have hts1 := hts.2 hts'
    rw [forall2_map hv hy, hy.length_eq]
    -- the partner of a valuation of the first scope
    let W : (Voc.𝕍 → Voc.𝔻) → (Voc.𝕍 → Voc.𝔻) := fun v' => (zip_val xs xs' hx hx' hl v').choose
    have hW : ∀ v', VRel (xs.zip xs') v' (W v') := fun v' => (zip_val xs xs' hx hx' hl v').choose_spec.1
    let F : (Voc.𝕍 → Voc.𝔻) → (Voc.𝕍 → Voc.𝔻) := fun v' y => if y ∈ φ'.fv then W v' y else w y
    have hFin : ∀ v', ∀ y ∈ φ'.fv, F v' y = W v' y := fun v' y hy' => if_pos hy'
    have hFout : ∀ v', ∀ y ∉ φ'.fv, F v' y = w y := fun v' y hy' => if_neg hy'
    have hFrel : ∀ v' x y, x ∈ φ.fv → VarRel (xs.zip xs') x y → v' x = F v' y := fun v' x y hx1 hr => by
      rw [hFin v' y ((alpha_fv_iff h hr).1 hx1)]; exact hW v' x y hr
    have hFsat : ∀ v', φ.sat σ v' i ↔ φ'.sat σ (F v') i := fun v' =>
      (alpha_sat h σ v' (W v') i (hW v')).trans (Mean.sat_congr φ' σ _ _ i fun y hy' => (hFin v' y hy').symm)
    -- pairs of group variables: the values of the group are the same on both sides
    have hgv : ∀ x y, x ∈ gs → VarRel (xs.zip xs') x y → y ∈ gs' → v x = w y := by
      have key : ∀ {l l' : List Voc.𝕍}, List.Forall₂ (VarRel env) l l' → List.Forall₂ (VarRel (xs.zip xs')) l l' →
          ∀ x y, x ∈ l → VarRel (xs.zip xs') x y → v x = w y := by
        intro l l' h1 h2
        induction h1 with
        | nil => intro x y hx1; cases hx1
        | cons a _ ih =>
          cases h2 with
          | cons b h2 =>
            intro x y hx1 hr
            rcases List.mem_cons.1 hx1 with rfl | hx1
            · rw [varRel_func hr b]; exact hv _ _ a
            · exact ih h2 x y hx1 hr
      exact fun x y hx1 hr _ => key hg hg' x y hx1 hr
    refine bij_multiset (A := {v' | φ.sat σ v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ.fv, v' x = v x})
      (B := {v' | φ'.sat σ v' i ∧ (∀ x ∈ gs', v' x = w x) ∧ ∀ x ∉ φ'.fv, v' x = w x})
      F ?_ ?_ ?_ (fun v' => ss.map (Term.eval Voc v')) (fun v' => ss'.map (Term.eval Voc v')) ?_
      (fun M => ys'.map w ∈ Voc.ωhat ω ys'.length M)
    · rintro v' ⟨hsat, hgr, -⟩
      refine ⟨(hFsat v').1 hsat, fun y hy' => ?_, hFout v'⟩
      obtain ⟨x, hx1, hr⟩ := forall2_mem_right hg' y hy'
      rw [← hFrel v' x y (hgs1 x hx1) hr, hgr x hx1]; exact hgv x y hx1 hr hy'
    · rintro w' ⟨hsat, hgr, hout⟩
      obtain ⟨v0, hr0, -⟩ := zip_val xs' xs hx' hx hl.symm w'
      have hv0 : ∀ x y, VarRel (xs.zip xs') x y → v0 x = w' y := fun x y hr => by
        have := varRel_swap hr; rw [zip_swap] at this; exact (hr0 y x this).symm
      let v' : Voc.𝕍 → Voc.𝔻 := fun x => if x ∈ φ.fv then v0 x else v x
      have hin : ∀ x ∈ φ.fv, v' x = v0 x := fun x hx1 => if_pos hx1
      have hFw : F v' = w' := by
        funext y
        by_cases hy' : y ∈ φ'.fv
        · obtain ⟨x, hx1, hr⟩ := alpha_fv h y hy'
          rw [← hFrel v' x y hx1 hr, hin x hx1]; exact hv0 x y hr
        · rw [hFout v' y hy', hout y hy']
      refine ⟨v', ⟨(hFsat v').2 (by rw [hFw]; exact hsat), fun x hx1 => ?_, fun x hx1 => if_neg hx1⟩, hFw⟩
      obtain ⟨y, hy', hr⟩ := forall2_mem_right (forall2_swap hg') x hx1
      have hr' := varRel_swap hr; rw [swap_swap] at hr'
      rw [hin x (hgs1 x hx1), hv0 x y hr', hgr y hy']; exact (hgv x y hx1 hr' hy').symm
    · rintro v1 ⟨-, -, ho1⟩ v2 ⟨-, -, ho2⟩ he
      funext x
      by_cases hxf : x ∈ φ.fv
      · obtain ⟨y, -, hr⟩ := alpha_fv' h x hxf
        rw [hFrel v1 x y hxf hr, hFrel v2 x y hxf hr, he]
      · rw [ho1 x hxf, ho2 x hxf]
    · rintro v' -
      rw [trels_eval (hW v') hs]
      refine List.map_congr_left fun t ht => ?_
      exact Draft.Term.eval_congr _ _ t fun y hy' => hFin v' y (hts' t ht hy')

/-- **Closed-scope α-equivalence is equivalence.** -/
theorem alpha_equiv {φ ψ : UFormula Voc} (h : Alpha [] φ ψ) : Equiv φ ψ := by
  refine ⟨Set.Subset.antisymm (fun x hx => ?_) (fun y hy => ?_), fun σ v i => alpha_sat h σ v v i
    (fun x y hxy => by cases hxy; rfl)⟩
  · obtain ⟨y, hy, hr⟩ := alpha_fv (alpha_symm h) x hx
    cases hr; exact hy
  · obtain ⟨x, hx, hr⟩ := alpha_fv h y hy
    cases hr; exact hx

end EnfflashVerified.Front
