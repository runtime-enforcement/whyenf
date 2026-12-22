/-
  **α-equivalence keeps the meaning** (`alpha_sat`): formulas that differ by the names of their
  bound variables (`Alpha env`, under the binders `env`, innermost first) have the same models
  under valuations that agree on the variables `env` relates (`VRel`). A let's definition is
  related under its parameters only. Aggregations are left out.
-/
import Proof.Logic.LetChain
import Proof.Front.Equiv

namespace EnfflashVerified.Front
open Paper Classical

variable {Voc : Vocabulary}

/-- `x` stands for `y` under the binders `env`. -/
def VarRel : List (Voc.𝕍 × Voc.𝕍) → Voc.𝕍 → Voc.𝕍 → Prop
  | [], x, y => x = y
  | (a, b) :: env, x, y => (x = a ∧ y = b) ∨ (x ≠ a ∧ y ≠ b ∧ VarRel env x y)

def VRel (env : List (Voc.𝕍 × Voc.𝕍)) (v w : Val Voc) : Prop := ∀ x y, VarRel env x y → v x = w y

theorem vrel_upd {env : List (Voc.𝕍 × Voc.𝕍)} {v w : Val Voc} (h : VRel env v w) (a b : Voc.𝕍)
    (d : Voc.𝔻) : VRel ((a, b) :: env) (v.upd a d) (w.upd b d) := by
  intro x y hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, hy, h'⟩
  · simp [Val.upd]
  · simp only [Val.upd, Function.update_of_ne hx, Function.update_of_ne hy]; exact h x y h'

mutual
inductive TRel (env : List (Voc.𝕍 × Voc.𝕍)) : Term Voc → Term Voc → Prop
  | var {x y : Voc.𝕍} : VarRel env x y → TRel env (.var x) (.var y)
  | const (c : Voc.𝔻) : TRel env (.const c) (.const c)
  | app (f : Voc.𝔽) {ts ts' : List (Term Voc)} : TRels env ts ts' → TRel env (.app f ts) (.app f ts')
inductive TRels (env : List (Voc.𝕍 × Voc.𝕍)) : List (Term Voc) → List (Term Voc) → Prop
  | nil : TRels env [] []
  | cons {t t' : Term Voc} {ts ts' : List (Term Voc)} : TRel env t t' → TRels env ts ts' →
      TRels env (t :: ts) (t' :: ts')
end

mutual
theorem trel_eval {env : List (Voc.𝕍 × Voc.𝕍)} {v w : Val Voc} (hv : VRel env v w) :
    ∀ {t t' : Term Voc}, TRel env t t' → Term.eval v t = Term.eval w t'
  | _, _, .var h => hv _ _ h
  | _, _, .const _ => rfl
  | _, _, .app f h => by simp only [Term.eval, trels_eval hv h]
theorem trels_eval {env : List (Voc.𝕍 × Voc.𝕍)} {v w : Val Voc} (hv : VRel env v w) :
    ∀ {ts ts' : List (Term Voc)}, TRels env ts ts' → Term.evalList v ts = Term.evalList w ts'
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [Term.evalList, trel_eval hv h, trels_eval hv hs]
end

mutual
theorem trel_vars {env : List (Voc.𝕍 × Voc.𝕍)} :
    ∀ {t t' : Term Voc}, TRel env t t' → ∀ y ∈ t'.vars, ∃ x ∈ t.vars, VarRel env x y
  | _, _, .var h, y, hy => by
    simp only [Term.vars, Set.mem_singleton_iff] at hy; subst hy; exact ⟨_, rfl, h⟩
  | _, _, .const _, y, hy => by simp [Term.vars] at hy
  | _, _, .app f h, y, hy => by simp only [Term.vars] at hy ⊢; exact trels_vars h y hy
theorem trels_vars {env : List (Voc.𝕍 × Voc.𝕍)} :
    ∀ {ts ts' : List (Term Voc)}, TRels env ts ts' → ∀ y ∈ Term.varsList ts', ∃ x ∈ Term.varsList ts, VarRel env x y
  | _, _, .nil, y, hy => by simp [Term.varsList] at hy
  | _, _, .cons h hs, y, hy => by
    simp only [Term.varsList, Set.mem_union] at hy ⊢
    rcases hy with hy | hy
    · obtain ⟨x, hx, hr⟩ := trel_vars h y hy; exact ⟨x, .inl hx, hr⟩
    · obtain ⟨x, hx, hr⟩ := trels_vars hs y hy; exact ⟨x, .inr hx, hr⟩
end

/-- **α-equivalence**, without aggregations. -/
inductive Alpha : List (Voc.𝕍 × Voc.𝕍) → UFormula Voc → UFormula Voc → Prop
  | top (env) : Alpha env .top .top
  | eq (env) {t t' : Term Voc} (c : Voc.𝔻) : TRel env t t' → Alpha env (.eq t c) (.eq t' c)
  | pred (env) (e : Voc.ℰ) {ts ts' : List (Term Voc)} : TRels env ts ts' → Alpha env (.pred e ts) (.pred e ts')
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
    ∀ v' : Val Voc, ∃ w' : Val Voc, VRel (xs.zip ys) v' w' ∧ ys.map w' = xs.map v'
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
    ∀ {t t' : Term Voc}, TRel env t t' → TRel (env.map Prod.swap) t' t
  | _, _, .var h => .var (varRel_swap h)
  | _, _, .const c => .const c
  | _, _, .app f h => .app f (trels_symm h)
theorem trels_symm {env : List (Voc.𝕍 × Voc.𝕍)} :
    ∀ {ts ts' : List (Term Voc)}, TRels env ts ts' → TRels (env.map Prod.swap) ts' ts
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (trel_symm h) (trels_symm hs)
end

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

/-- The free variables of the second formula stand for some of the first. -/
theorem alpha_fv : ∀ {env : List (Voc.𝕍 × Voc.𝕍)} {φ ψ : UFormula Voc}, Alpha env φ ψ →
    ∀ y ∈ ψ.fv, ∃ x ∈ φ.fv, VarRel env x y
  | _, _, _, .top _, y, hy => by simp [UFormula.fv] at hy
  | _, _, _, .eq _ _ h, y, hy => trel_vars h y hy
  | _, _, _, .pred _ _ h, y, hy => trels_vars h y hy
  | _, _, _, .neg h, y, hy => alpha_fv h y hy
  | _, _, _, .next _ h, y, hy | _, _, _, .prev _ h, y, hy => alpha_fv h y hy
  | _, _, _, .and h h', y, hy | _, _, _, .since _ h h', y, hy | _, _, _, .«until» _ h h', y, hy => by
    simp only [UFormula.fv, Set.mem_union] at hy ⊢
    rcases hy with hy | hy
    · obtain ⟨x, hx, hr⟩ := alpha_fv h y hy; exact ⟨x, .inl hx, hr⟩
    · obtain ⟨x, hx, hr⟩ := alpha_fv h' y hy; exact ⟨x, .inr hx, hr⟩
  | _, _, _, .ex a b h, y, hy => by
    simp only [UFormula.fv, Set.mem_diff, Set.mem_singleton_iff] at hy ⊢
    obtain ⟨x, hx, hr⟩ := alpha_fv h y hy.1
    rcases hr with ⟨-, h2⟩ | ⟨h1, -, h3⟩
    · exact absurd h2 hy.2
    · exact ⟨x, ⟨hx, h1⟩, h3⟩
  | _, _, _, .letin _ _ _ _ _ _ _ h', y, hy => alpha_fv h' y hy

/-- **α-equivalent formulas have the same models** under related valuations. -/
theorem alpha_sat : ∀ {env : List (Voc.𝕍 × Voc.𝕍)} {φ ψ : UFormula Voc}, Alpha env φ ψ →
    ∀ (σ : Str Voc.toSignature) (v w : Val Voc) (i : ℕ), VRel env v w → (φ.sat σ v i ↔ ψ.sat σ w i)
  | _, _, _, .top _, σ, v, w, i, _ => Iff.rfl
  | _, _, _, .eq _ c h, σ, v, w, i, hv => by simp only [UFormula.sat, trel_eval hv h]
  | _, _, _, .pred _ e h, σ, v, w, i, hv => by simp only [UFormula.sat, trels_eval hv h]
  | _, _, _, .neg h, σ, v, w, i, hv => not_congr (alpha_sat h σ v w i hv)
  | _, _, _, .and h h', σ, v, w, i, hv => and_congr (alpha_sat h σ v w i hv) (alpha_sat h' σ v w i hv)
  | _, _, _, .ex a b h, σ, v, w, i, hv =>
    exists_congr fun d => alpha_sat h σ _ _ i (vrel_upd hv a b d)
  | _, _, _, .next I h, σ, v, w, i, hv => and_congr (alpha_sat h σ v w _ hv) Iff.rfl
  | _, _, _, .prev I h, σ, v, w, i, hv => and_congr Iff.rfl (and_congr (alpha_sat h σ v w _ hv) Iff.rfl)
  | _, _, _, .since I h h', σ, v, w, i, hv => by
    simp only [UFormula.sat]
    exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (alpha_sat h' σ v w j hv) (forall_congr' fun k => imp_congr_right fun _ =>
        imp_congr_right fun _ => alpha_sat h σ v w k hv)))
  | _, _, _, .«until» I h h', σ, v, w, i, hv => by
    simp only [UFormula.sat]
    exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (alpha_sat h' σ v w j hv) (forall_congr' fun k => imp_congr_right fun _ =>
        imp_congr_right fun _ => alpha_sat h σ v w k hv)))
  | _, _, _, @Alpha.letin _ _ φ φ' _ _ e xs ys hx hy hl h h', σ, v, w, i, hv => by
    simp only [UFormula.sat]
    have hs : σ.extend e xs φ.fv (fun v' j => φ.sat σ v' j) = σ.extend e ys φ'.fv (fun v' j => φ'.sat σ v' j) := by
      unfold Str.extend; congr 1; funext j; ext ev
      simp only [Set.mem_union, Set.mem_setOf_eq]
      refine or_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
      · rintro ⟨v', hc, hm, hsat⟩
        obtain ⟨w', hvw, hm'⟩ := zip_val xs ys hx hy hl v'
        refine ⟨w', fun y hy' => ?_, hm'.trans hm, (alpha_sat h σ v' w' j hvw).1 hsat⟩
        obtain ⟨x, hx', hr⟩ := alpha_fv h y hy'
        rw [← hvw x y hr]; exact hc x hx'
      · rintro ⟨w', hc, hm, hsat⟩
        have hsym : Alpha (ys.zip xs) φ' φ := by
          have := alpha_symm h; rwa [zip_swap] at this
        obtain ⟨v', hwv, hm'⟩ := zip_val ys xs hy hx hl.symm w'
        have hvw : VRel (xs.zip ys) v' w' := fun x y hr => by
          have := varRel_swap hr; rw [zip_swap] at this; exact (hwv y x this).symm
        refine ⟨v', fun x hx' => ?_, hm'.trans hm, (alpha_sat h σ v' w' j hvw).2 hsat⟩
        obtain ⟨y, hy', hr⟩ := alpha_fv hsym x hx'
        have := varRel_swap hr; rw [zip_swap] at this
        rw [hvw x y this]; exact hc y hy'
    rw [hs]; exact alpha_sat h' _ v w i hv

/-- **Closed-scope α-equivalence is equivalence.** -/
theorem alpha_equiv {φ ψ : UFormula Voc} (h : Alpha [] φ ψ) : Equiv φ ψ := by
  refine ⟨Set.Subset.antisymm (fun x hx => ?_) (fun y hy => ?_), fun σ v i => alpha_sat h σ v v i
    (fun x y hxy => by cases hxy; rfl)⟩
  · obtain ⟨y, hy, hr⟩ := alpha_fv (alpha_symm h) x hx
    cases hr; exact hy
  · obtain ⟨x, hx, hr⟩ := alpha_fv h y hy
    cases hr; exact hx

end EnfflashVerified.Front
