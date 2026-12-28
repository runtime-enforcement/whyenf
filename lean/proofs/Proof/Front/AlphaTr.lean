/-
  **The compiler's α-check gives `Alpha`** (`formula_alpha`): if `F.alpha env f g`, the formulas
  of `f` and `g` are α-equivalent under the numbers of `env`'s variables, if the numbering of
  variables is injective. With `alpha_sat`, the result of `convertVars`, when it passes the
  check, means what its input means. An aggregation's terms and body are related under the
  pairing of the two scopes (`Efc.aggScope`).
-/
import Proof.Front.Alpha
import Proof.Compiler.FormVars
import Efc.Rename

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [Efc.VarLike ν] [LawfulBEq ν] {N : Names ν V}
  {X : Set ν} (hinj : ∀ x ∈ X, ∀ y ∈ X, N.var x = N.var y → x = y)
  (hfl : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b)

/-- The variables of `env` are in `X`. -/
def EnvIn (X : Set ν) (env : List (ν × ν)) : Prop := ∀ p ∈ env, p.1 ∈ X ∧ p.2 ∈ X

def envN (N : Names ν V) (env : List (ν × ν)) : List (Aeneas.Std.U32 × Aeneas.Std.U32) :=
  env.map fun p => (N.var p.1, N.var p.2)

include hinj in
theorem vrel_rel : ∀ (env : List (ν × ν)) (x y : ν), EnvIn X env → x ∈ X → y ∈ X → Efc.vrel env x y = true →
    VarRel (Voc := S.voc) (envN N env) (N.var x) (N.var y)
  | [], x, y, _, _, _, h => by simp only [Efc.vrel, beq_iff_eq] at h; subst h; rfl
  | (a, b) :: env, x, y, he, hx, hy, h => by
    simp only [Efc.vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact .inl ⟨rfl, rfl⟩
    · have hab := he (a, b) List.mem_cons_self
      exact .inr ⟨fun h => h1 (hinj x hx a hab.1 h), fun h => h2 (hinj y hy b hab.2 h),
        vrel_rel env x y (fun p hp => he p (List.mem_cons_of_mem _ hp)) hx hy h3⟩

include hfl in
theorem dom_same {d d' : Efc.Dom} (h : Efc.Dom.same d d' = true) : N.dom d = N.dom d' :=
  hfl _ _ (by cases d <;> cases d' <;> exact h)

include hinj hfl in
mutual
theorem term_alpha (env : List (ν × ν)) (he : EnvIn X env) : ∀ (t t' : Efc.Term ν),
    (∀ x ∈ Efc.Term.allVars t, x ∈ X) → (∀ x ∈ Efc.Term.allVars t', x ∈ X) → Efc.Term.alpha env t t' = true →
    TRel (envN N env) (term (S := S) N t) (term N t')
  | .var x, .var y, hX, hX', h => .var (vrel_rel hinj env x y he (hX x (by simp [Efc.Term.allVars]))
      (hX' y (by simp [Efc.Term.allVars])) h)
  | .const d, .const d', _, _, h => by
    have : N.dom d = N.dom d' := dom_same hfl (by simpa [Efc.Term.alpha] using h)
    simp only [term]; rw [this]; exact .const _
  | .app f ts, .app f' ts', hX, hX', h => by
    simp only [Efc.Term.alpha, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .app _ (terms_alpha env he ts ts' (fun x hx => hX x (by simpa [Efc.Term.allVars] using hx))
      (fun x hx => hX' x (by simpa [Efc.Term.allVars] using hx)) h)
  | .var _, .const _, _, _, h | .var _, .app .., _, _, h | .const _, .var _, _, _, h | .const _, .app .., _, _, h
  | .app .., .var _, _, _, h | .app .., .const _, _, _, h => by simp [Efc.Term.alpha] at h
theorem terms_alpha (env : List (ν × ν)) (he : EnvIn X env) : ∀ (ts ts' : List (Efc.Term ν)),
    (∀ x ∈ Efc.Term.allVarsL ts, x ∈ X) → (∀ x ∈ Efc.Term.allVarsL ts', x ∈ X) →
    Efc.Term.alphaList env ts ts' = true → TRels (envN N env) (terms (S := S) N ts) (terms N ts')
  | [], [], _, _, _ => .nil
  | t :: ts, t' :: ts', hX, hX', h => by
    simp only [Efc.Term.alphaList, Bool.and_eq_true] at h
    exact .cons (term_alpha env he t t' (fun x hx => hX x (by simp [Efc.Term.allVarsL, hx]))
      (fun x hx => hX' x (by simp [Efc.Term.allVarsL, hx])) h.1)
      (terms_alpha env he ts ts' (fun x hx => hX x (by simp [Efc.Term.allVarsL, hx]))
        (fun x hx => hX' x (by simp [Efc.Term.allVarsL, hx])) h.2)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [Efc.Term.alphaList] at h
end


omit [LawfulBEq ν] in
theorem envN_zip (xs ys : List ν) : envN N (xs.zip ys) = (xs.map N.var).zip (ys.map N.var) := by
  unfold envN
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys with
    | nil => simp
    | cons y ys => simp [ih]

theorem nodupB_nodup : ∀ (xs : List ν), Efc.nodupB xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [Efc.nodupB, Bool.and_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodupB_nodup xs h.2⟩
    have := List.elem_eq_true_of_mem hm
    simp_all

omit [LawfulBEq ν] in
theorem mem_uniqB {α : Type} [BEq α] : ∀ {xs : List α} {x : α}, x ∈ Efc.uniqB xs → x ∈ xs
  | [], x, h => by simp [Efc.uniqB] at h
  | a :: xs, x, h => by
    simp only [Efc.uniqB, List.mem_cons, List.mem_filter] at h
    rcases h with rfl | ⟨h, -⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_uniqB h)

omit [LawfulBEq ν] in
/-- The scopes' variables are the aggregations'. -/
theorem mem_aggScope {ts ts' : List (Efc.Term ν)} {gs gs' : List ν} {f f' : Efc.F ν Unit} {p : ν × ν} (h : p ∈ Efc.aggScope ts gs f ts' gs' f') :
    p.1 ∈ gs ++ Efc.Term.allVarsL ts ++ Efc.F.allVars f ∧ p.2 ∈ gs' ++ Efc.Term.allVarsL ts' ++ Efc.F.allVars f' :=
  List.of_mem_zip (List.mem_filter.1 (mem_uniqB h)).1

include hinj in
theorem pairs_rel (env : List (ν × ν)) (he : EnvIn X env) : ∀ (l1 l2 : List ν), (∀ x ∈ l1, x ∈ X) →
    (∀ x ∈ l2, x ∈ X) → Efc.pairsRel env l1 l2 = true →
    List.Forall₂ (VarRel (Voc := S.voc) (envN N env)) (l1.map N.var) (l2.map N.var)
  | [], [], _, _, _ => .nil
  | a :: l1, b :: l2, h1, h2, h => by
    simp only [Efc.pairsRel, List.length_cons, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true] at h
    exact .cons (vrel_rel hinj env a b he (h1 a List.mem_cons_self) (h2 b List.mem_cons_self) h.2.1)
      (pairs_rel env he l1 l2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) (by simp [Efc.pairsRel, h.1, h.2.2]))
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [Efc.pairsRel] at h

set_option maxHeartbeats 1000000 in
include hinj hfl in
mutual
theorem form_alpha (env : List (ν × ν)) (he : EnvIn X env) : ∀ (f g : Efc.Form ν Unit) {φ : UFormula S.voc},
    (∀ x ∈ Efc.Form.allVars f, x ∈ X) → (∀ x ∈ Efc.Form.allVars g, x ∈ X) → Efc.Form.alpha env f g = true → form N f = some φ →
    ∃ ψ, form N g = some ψ ∧ Alpha (envN N env) φ ψ
  | .TT, g, φ, hX, hX', h, hf => by
    cases g <;> simp [Efc.Form.alpha] at h
    simp only [form, Option.some.injEq] at hf; subst hf; exact ⟨_, rfl, .top _⟩
  | .FF, g, φ, hX, hX', h, hf => by
    cases g <;> simp [Efc.Form.alpha] at h
    simp only [form, Option.some.injEq] at hf; subst hf; exact ⟨_, rfl, .neg (.top _)⟩
  | .eqConst t d, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i t' d'
    have : N.dom d = N.dom d' := dom_same hfl h.2
    simp only [form, Option.some.injEq] at hf; subst hf
    rw [this]
    exact ⟨_, rfl, .eq _ _ (term_alpha hinj hfl env he t t' (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h.1)⟩
  | .pred p ts, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [form, Option.some.injEq] at hf; subst hf
    exact ⟨_, rfl, .pred _ _ (terms_alpha hinj hfl env he _ _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h)⟩
  | .pred' p ts _, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [form, Option.some.injEq] at hf; subst hf
    exact ⟨_, rfl, .pred _ _ (terms_alpha hinj hfl env he _ _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h)⟩
  | .flet n ty vs a b, g, φ, hX, hX', h, hf | .flet' n ty vs a b, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rename_i n' ty' vs' a' b'
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, hl⟩, hnx⟩, hny⟩, -⟩, -⟩, ha⟩, hb⟩ := h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    obtain ⟨z, hz, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha _ (fun p hp => by
      have hz := List.of_mem_zip hp
      exact ⟨hX _ (by simp only [Efc.Form.allVars, List.mem_append]; exact .inl (.inl hz.1)),
        hX' _ (by simp only [Efc.Form.allVars, List.mem_append]; exact .inl (.inl hz.2))⟩) a a' (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) ha hx
    obtain ⟨z', hz', ez⟩ := formula_alpha env he b b' (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) hb hz
    refine ⟨_, by simp only [form, hx', hz']; rfl, ?_⟩
    have hm : ∀ (us : List (ν × Option Efc.Ty)), us.map (fun p => N.var p.1) = (us.map (·.1)).map N.var := by
      intro us; simp
    rw [hm vs, hm vs']
    refine .letin _ _ _
      (List.Nodup.map_on (fun x hx y hy e => hinj x (hX x (by simp only [Efc.Form.allVars, List.mem_append]; exact .inl (.inl hx)))
        y (hX y (by simp only [Efc.Form.allVars, List.mem_append]; exact .inl (.inl hy))) e) (nodupB_nodup _ hnx))
      (List.Nodup.map_on (fun x hx y hy e => hinj x (hX' x (by simp only [Efc.Form.allVars, List.mem_append]; exact .inl (.inl hx)))
        y (hX' y (by simp only [Efc.Form.allVars, List.mem_append]; exact .inl (.inl hy))) e) (nodupB_nodup _ hny))
      (by simpa using hl) ?_ ez
    rw [← envN_zip]; exact ex
  | .agg y op t gs a, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rename_i y' op' t' gs' a'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hy⟩, hg⟩, hl⟩, hn⟩, hn'⟩, hg'⟩, ht⟩, ha⟩ := h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    have hS : ∀ z ∈ (Efc.aggScope [t] gs a [t'] gs' a').map (·.1), z ∈ X := fun z hz => hX z (by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      have := (mem_aggScope hp).1; simp only [Efc.Term.allVarsL, List.mem_append, List.append_nil] at this
      simp only [Efc.Form.allVars, List.mem_cons, List.mem_append]; tauto)
    have hS' : ∀ z ∈ (Efc.aggScope [t] gs a [t'] gs' a').map (·.2), z ∈ X := fun z hz => hX' z (by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      have := (mem_aggScope hp).2; simp only [Efc.Term.allVarsL, List.mem_append, List.append_nil] at this
      simp only [Efc.Form.allVars, List.mem_cons, List.mem_append]; tauto)
    have heS : EnvIn X (((Efc.aggScope [t] gs a [t'] gs' a').map (·.1)).zip ((Efc.aggScope [t] gs a [t'] gs' a').map (·.2))) := fun p hp =>
      ⟨hS _ (List.of_mem_zip hp).1, hS' _ (List.of_mem_zip hp).2⟩
    obtain ⟨x', hx', ex⟩ := formula_alpha _ heS a a' (fun z hz => hX z (by simp [Efc.Form.allVars, hz]))
      (fun z hz => hX' z (by simp [Efc.Form.allVars, hz])) ha hx
    refine ⟨_, by simp only [form, hx']; rfl, ?_⟩
    refine .agg _ (((Efc.aggScope [t] gs a [t'] gs' a').map (·.1)).map N.var) (((Efc.aggScope [t] gs a [t'] gs' a').map (·.2)).map N.var)
      (List.Nodup.map_on (fun z hz w hw e => hinj z (hS z hz) w (hS w hw) e) (nodupB_nodup _ hn))
      (List.Nodup.map_on (fun z hz w hw e => hinj z (hS' z hz) w (hS' w hw) e) (nodupB_nodup _ hn'))
      (by simpa using hl)
      (.cons (vrel_rel hinj env y y' he (hX y (by simp [Efc.Form.allVars])) (hX' y' (by simp [Efc.Form.allVars])) hy) .nil)
      (pairs_rel hinj env he gs gs' (fun z hz => hX z (by simp [Efc.Form.allVars, hz]))
        (fun z hz => hX' z (by simp [Efc.Form.allVars, hz])) hg) ?_ ?_ ?_
    · rw [← envN_zip]
      exact pairs_rel hinj _ heS gs gs' (fun z hz => hX z (by simp [Efc.Form.allVars, hz]))
        (fun z hz => hX' z (by simp [Efc.Form.allVars, hz])) hg'
    · rw [← envN_zip]
      exact .cons (term_alpha hinj hfl _ heS t t' (fun z hz => hX z (by simp [Efc.Form.allVars, hz]))
        (fun z hz => hX' z (by simp [Efc.Form.allVars, hz])) ht) .nil
    · rw [← envN_zip]; exact ex
  | .top ys op ts gs a, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rename_i ys' op' ts' gs' a'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hy⟩, hg⟩, hl⟩, hn⟩, hn'⟩, hg'⟩, ht⟩, ha⟩ := h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    have hS : ∀ z ∈ (Efc.aggScope ts gs a ts' gs' a').map (·.1), z ∈ X := fun z hz => hX z (by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      have := (mem_aggScope hp).1; simp only [List.mem_append] at this
      simp only [Efc.Form.allVars, List.mem_append]; tauto)
    have hS' : ∀ z ∈ (Efc.aggScope ts gs a ts' gs' a').map (·.2), z ∈ X := fun z hz => hX' z (by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      have := (mem_aggScope hp).2; simp only [List.mem_append] at this
      simp only [Efc.Form.allVars, List.mem_append]; tauto)
    have heS : EnvIn X (((Efc.aggScope ts gs a ts' gs' a').map (·.1)).zip ((Efc.aggScope ts gs a ts' gs' a').map (·.2))) := fun p hp =>
      ⟨hS _ (List.of_mem_zip hp).1, hS' _ (List.of_mem_zip hp).2⟩
    obtain ⟨x', hx', ex⟩ := formula_alpha _ heS a a' (fun z hz => hX z (by simp [Efc.Form.allVars, hz]))
      (fun z hz => hX' z (by simp [Efc.Form.allVars, hz])) ha hx
    refine ⟨_, by simp only [form, hx']; rfl, ?_⟩
    refine .agg _ (((Efc.aggScope ts gs a ts' gs' a').map (·.1)).map N.var) (((Efc.aggScope ts gs a ts' gs' a').map (·.2)).map N.var)
      (List.Nodup.map_on (fun z hz w hw e => hinj z (hS z hz) w (hS w hw) e) (nodupB_nodup _ hn))
      (List.Nodup.map_on (fun z hz w hw e => hinj z (hS' z hz) w (hS' w hw) e) (nodupB_nodup _ hn'))
      (by simpa using hl)
      (pairs_rel hinj env he ys ys' (fun z hz => hX z (by simp [Efc.Form.allVars, hz]))
        (fun z hz => hX' z (by simp [Efc.Form.allVars, hz])) hy)
      (pairs_rel hinj env he gs gs' (fun z hz => hX z (by simp [Efc.Form.allVars, hz]))
        (fun z hz => hX' z (by simp [Efc.Form.allVars, hz])) hg) ?_ ?_ ?_
    · rw [← envN_zip]
      exact pairs_rel hinj _ heS gs gs' (fun z hz => hX z (by simp [Efc.Form.allVars, hz]))
        (fun z hz => hX' z (by simp [Efc.Form.allVars, hz])) hg'
    · rw [← envN_zip]
      exact terms_alpha hinj hfl _ heS ts ts' (fun z hz => hX z (by simp [Efc.Form.allVars, hz]))
        (fun z hz => hX' z (by simp [Efc.Form.allVars, hz])) ht
    · rw [← envN_zip]; exact ex
  | .neg a, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env he a _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h hx
    exact ⟨_, by simp only [form, hx']; rfl, .neg ex⟩
  | .and sd fs, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form] at hf ⊢
    exact conj_alpha env he fs _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h hf
  | .or sd fs, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form] at hf ⊢
    exact disj_alpha env he fs _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h hf
  | .imp sd a b, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    obtain ⟨z, hz, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env he a _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h.1 hx
    obtain ⟨z', hz', ez⟩ := formula_alpha env he b _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h.2 hz
    exact ⟨_, by simp only [form, hx', hz']; rfl, .neg (.and ex (.neg ez))⟩
  | .exists y a, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha _ (fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hX _ (by simp [Efc.Form.allVars]), hX' _ (by simp [Efc.Form.allVars])⟩
      · exact he p hp) a _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h hx
    exact ⟨_, by simp only [form, hx']; rfl, .ex _ _ ex⟩
  | .forall y a, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha _ (fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hX _ (by simp [Efc.Form.allVars]), hX' _ (by simp [Efc.Form.allVars])⟩
      · exact he p hp) a _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h hx
    exact ⟨_, by simp only [form, hx']; rfl, .neg (.ex _ _ (.neg ex))⟩
  | .prev i a, g, φ, hX, hX', h, hf | .next i a, g, φ, hX, hX', h, hf | .once i a, g, φ, hX, hX', h, hf
  | .eventually i a, g, φ, hX, hX', h, hf | .historically i a, g, φ, hX, hX', h, hf | .always i a, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨I, hI, hf⟩ := bind_some hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env he a _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h hx
    refine ⟨_, by simp only [form, hx', hI]; rfl, ?_⟩
    first
      | exact .prev _ ex
      | exact .next _ ex
      | exact .since _ (.top _) ex
      | exact .«until» _ (.top _) ex
      | exact .neg (.since _ (.top _) (.neg ex))
      | exact .neg (.«until» _ (.top _) (.neg ex))
  | .since sd i a b, g, φ, hX, hX', h, hf | .until sd i a b, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ha⟩, hb⟩ := h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨I, hI, hf⟩ := bind_some hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    obtain ⟨z, hz, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env he a _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) ha hx
    obtain ⟨z', hz', ez⟩ := formula_alpha env he b _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) hb hz
    refine ⟨_, by simp only [form, hx', hz', hI]; rfl, ?_⟩
    first
      | exact .since _ ex ez
      | exact .«until» _ ex ez
  | .type a _, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form] at hf ⊢
    exact formula_alpha env he a _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h hf
  | .label _ a, g, φ, hX, hX', h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form] at hf ⊢
    exact formula_alpha env he a _ (fun x hx => hX x (by simp [Efc.Form.allVars, hx])) (fun x hx => hX' x (by simp [Efc.Form.allVars, hx])) h hf

theorem formula_alpha (env : List (ν × ν)) (he : EnvIn X env) : ∀ (f g : Efc.F ν Unit) {φ : UFormula S.voc},
    (∀ x ∈ Efc.F.allVars f, x ∈ X) → (∀ x ∈ Efc.F.allVars g, x ∈ X) →
    Efc.F.alpha env f g = true → formula N f = some φ →
    ∃ ψ, formula N g = some ψ ∧ Alpha (envN N env) φ ψ
  | .mk f (), .mk g (), φ, hX, hX', h, hf => form_alpha env he f g (fun x hx => hX x (by simpa [Efc.F.allVars] using hx))
      (fun x hx => hX' x (by simpa [Efc.F.allVars] using hx)) h hf

theorem conj_alpha (env : List (ν × ν)) (he : EnvIn X env) : ∀ (fs gs : List (Efc.F ν Unit)) {φ : UFormula S.voc},
    (∀ x ∈ Efc.F.allVarsL fs, x ∈ X) → (∀ x ∈ Efc.F.allVarsL gs, x ∈ X) → Efc.F.alphaList env fs gs = true → conj N fs = some φ →
    ∃ ψ, conj N gs = some ψ ∧ Alpha (envN N env) φ ψ
  | [], [], φ, _, _, _, hf => by
    simp only [conj, Option.some.injEq] at hf; subst hf; exact ⟨_, rfl, .top _⟩
  | [f], [g], φ, hX, hX', h, hf => by
    simp only [Efc.F.alphaList, Bool.and_true] at h
    exact formula_alpha env he f g (fun x hx => hX x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inl hx)) (fun x hx => hX' x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inl hx)) h hf
  | f :: f2 :: fs, g :: g2 :: gs, φ, hX, hX', h, hf => by
    simp only [Efc.F.alphaList, Bool.and_eq_true] at h
    simp only [conj, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    obtain ⟨z, hz, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env he f g (fun x hx => hX x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inl hx)) (fun x hx => hX' x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inl hx)) h.1 hx
    obtain ⟨z', hz', ez⟩ := conj_alpha env he (f2 :: fs) (g2 :: gs) (fun x hx => hX x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inr hx)) (fun x hx => hX' x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inr hx))
      (by simp only [Efc.F.alphaList, Bool.and_eq_true]; exact h.2) hz
    exact ⟨_, by simp only [conj, hx', hz']; rfl, .and ex ez⟩
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => by simp [Efc.F.alphaList] at h
  | [_], _ :: _ :: _, _, _, _, h, _ | _ :: _ :: _, [_], _, _, _, h, _ => by simp [Efc.F.alphaList] at h

theorem disj_alpha (env : List (ν × ν)) (he : EnvIn X env) : ∀ (fs gs : List (Efc.F ν Unit)) {φ : UFormula S.voc},
    (∀ x ∈ Efc.F.allVarsL fs, x ∈ X) → (∀ x ∈ Efc.F.allVarsL gs, x ∈ X) → Efc.F.alphaList env fs gs = true → disj N fs = some φ →
    ∃ ψ, disj N gs = some ψ ∧ Alpha (envN N env) φ ψ
  | [], [], φ, _, _, _, hf => by
    simp only [disj, Option.some.injEq] at hf; subst hf; exact ⟨_, rfl, .neg (.top _)⟩
  | [f], [g], φ, hX, hX', h, hf => by
    simp only [Efc.F.alphaList, Bool.and_true] at h
    exact formula_alpha env he f g (fun x hx => hX x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inl hx)) (fun x hx => hX' x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inl hx)) h hf
  | f :: f2 :: fs, g :: g2 :: gs, φ, hX, hX', h, hf => by
    simp only [Efc.F.alphaList, Bool.and_eq_true] at h
    simp only [disj, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    obtain ⟨z, hz, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env he f g (fun x hx => hX x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inl hx)) (fun x hx => hX' x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inl hx)) h.1 hx
    obtain ⟨z', hz', ez⟩ := disj_alpha env he (f2 :: fs) (g2 :: gs) (fun x hx => hX x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inr hx)) (fun x hx => hX' x (by rw [Efc.F.allVarsL, List.mem_append]; exact .inr hx))
      (by simp only [Efc.F.alphaList, Bool.and_eq_true]; exact h.2) hz
    exact ⟨_, by simp only [disj, hx', hz']; rfl, .neg (.and (.neg ex) (.neg ez))⟩
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => by simp [Efc.F.alphaList] at h
  | [_], _ :: _ :: _, _, _, _, h, _ | _ :: _ :: _, [_], _, _, _, h, _ => by simp [Efc.F.alphaList] at h
end

include hinj hfl in
/-- **A result of `convertVars` that passes the check means what its input means.** -/
theorem convert_equiv {f g : Efc.F ν Unit} (hfX : ∀ x ∈ Efc.F.allVars f, x ∈ X)
    (hgX : ∀ x ∈ Efc.F.allVars g, x ∈ X) (h : Efc.F.alpha [] f g = true) {φ : UFormula S.voc}
    (hf : formula N f = some φ) : ∃ ψ, formula N g = some ψ ∧ Equiv φ ψ := by
  obtain ⟨ψ, hg, ha⟩ := formula_alpha hinj hfl [] (fun p hp => by cases hp) f g hfX hgX h hf
  exact ⟨ψ, hg, alpha_equiv ha⟩

end EnfflashVerified.Front
