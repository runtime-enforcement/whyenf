/-
  **The compiler's α-check gives `Alpha`** (`formula_alpha`): if `F.alpha env f g`, the formulas
  of `f` and `g` are α-equivalent under the numbers of `env`'s variables, if the numbering of
  variables is injective. With `alpha_sat`, the result of `convertVars`, when it passes the
  check, means what its input means.
-/
import Proof.Front.Alpha
import Proof.Compiler.FormVars
import Efc.Rename

namespace EnfflashVerified.Front
open Paper

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [Efc.VarLike ν] [LawfulBEq ν] {N : Names ν V}
  (hinj : Function.Injective N.var)

def envN (N : Names ν V) (env : List (ν × ν)) : List (Aeneas.Std.U32 × Aeneas.Std.U32) :=
  env.map fun p => (N.var p.1, N.var p.2)

include hinj in
theorem vrel_rel : ∀ (env : List (ν × ν)) (x y : ν), Efc.vrel env x y = true →
    VarRel (Voc := S.voc) (envN N env) (N.var x) (N.var y)
  | [], x, y, h => by simp only [Efc.vrel, beq_iff_eq] at h; subst h; rfl
  | (a, b) :: env, x, y, h => by
    simp only [Efc.vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨fun h => h1 (hinj h), fun h => h2 (hinj h), vrel_rel env x y h3⟩

theorem dom_same {d d' : Efc.Dom} (h : Efc.Dom.same d d' = true) : d = d' := by
  cases d <;> cases d' <;> simp_all [Efc.Dom.same]

include hinj in
mutual
theorem term_alpha (env : List (ν × ν)) : ∀ (t t' : Efc.Term ν), Efc.Term.alpha env t t' = true →
    TRel (envN N env) (term (S := S) N t) (term N t')
  | .var x, .var y, h => .var (vrel_rel hinj env x y h)
  | .const d, .const d', h => by
    have : d = d' := dom_same (by simpa [Efc.Term.alpha] using h)
    subst this; exact .const _
  | .app f ts, .app f' ts', h => by
    simp only [Efc.Term.alpha, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .app _ (terms_alpha env ts ts' h)
  | .var _, .const _, h | .var _, .app .., h | .const _, .var _, h | .const _, .app .., h
  | .app .., .var _, h | .app .., .const _, h => by simp [Efc.Term.alpha] at h
theorem terms_alpha (env : List (ν × ν)) : ∀ (ts ts' : List (Efc.Term ν)), Efc.Term.alphaList env ts ts' = true →
    TRels (envN N env) (terms (S := S) N ts) (terms N ts')
  | [], [], _ => .nil
  | t :: ts, t' :: ts', h => by
    simp only [Efc.Term.alphaList, Bool.and_eq_true] at h
    exact .cons (term_alpha env t t' h.1) (terms_alpha env ts ts' h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [Efc.Term.alphaList] at h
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

include hinj in
mutual
theorem form_alpha (env : List (ν × ν)) : ∀ (f g : Efc.Form ν Unit) {φ : UFormula S.voc},
    Efc.Form.alpha env f g = true → form N f = some φ →
    ∃ ψ, form N g = some ψ ∧ Alpha (envN N env) φ ψ
  | .TT, g, φ, h, hf => by
    cases g <;> simp [Efc.Form.alpha] at h
    simp only [form, Option.some.injEq] at hf; subst hf; exact ⟨_, rfl, .top _⟩
  | .FF, g, φ, h, hf => by
    cases g <;> simp [Efc.Form.alpha] at h
    simp only [form, Option.some.injEq] at hf; subst hf; exact ⟨_, rfl, .neg (.top _)⟩
  | .eqConst t d, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i t' d'
    have : d = d' := dom_same h.2
    subst this
    simp only [form, Option.some.injEq] at hf; subst hf
    exact ⟨_, rfl, .eq _ _ (term_alpha hinj env t t' h.1)⟩
  | .pred p ts, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [form, Option.some.injEq] at hf; subst hf
    exact ⟨_, rfl, .pred _ _ (terms_alpha hinj env _ _ h)⟩
  | .pred' p ts _, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [form, Option.some.injEq] at hf; subst hf
    exact ⟨_, rfl, .pred _ _ (terms_alpha hinj env _ _ h)⟩
  | .flet n ty vs a b, g, φ, h, hf | .flet' n ty vs a b, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rename_i n' ty' vs' a' b'
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, hl⟩, hnx⟩, hny⟩, -⟩, -⟩, ha⟩, hb⟩ := h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    obtain ⟨z, hz, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha _ a a' ha hx
    obtain ⟨z', hz', ez⟩ := formula_alpha env b b' hb hz
    refine ⟨_, by simp only [form, hx', hz']; rfl, ?_⟩
    have hm : ∀ (us : List (ν × Option Efc.Ty)), us.map (fun p => N.var p.1) = (us.map (·.1)).map N.var := by
      intro us; simp
    rw [hm vs, hm vs']
    refine .letin _ _ _ ((nodupB_nodup _ hnx).map hinj) ((nodupB_nodup _ hny).map hinj)
      (by simpa using hl) ?_ ez
    rw [← envN_zip]; exact ex
  | .agg .., g, φ, h, _ | .top .., g, φ, h, _ => by cases g <;> simp [Efc.Form.alpha] at h
  | .neg a, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env a _ h hx
    exact ⟨_, by simp only [form, hx']; rfl, .neg ex⟩
  | .and sd fs, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form] at hf ⊢
    exact conj_alpha env fs _ h hf
  | .or sd fs, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form] at hf ⊢
    exact disj_alpha env fs _ h hf
  | .imp sd a b, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    obtain ⟨z, hz, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env a _ h.1 hx
    obtain ⟨z', hz', ez⟩ := formula_alpha env b _ h.2 hz
    exact ⟨_, by simp only [form, hx', hz']; rfl, .neg (.and ex (.neg ez))⟩
  | .exists y a, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha _ a _ h hx
    exact ⟨_, by simp only [form, hx']; rfl, .ex _ _ ex⟩
  | .forall y a, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha _ a _ h hx
    exact ⟨_, by simp only [form, hx']; rfl, .neg (.ex _ _ (.neg ex))⟩
  | .prev i a, g, φ, h, hf | .next i a, g, φ, h, hf | .once i a, g, φ, h, hf
  | .eventually i a, g, φ, h, hf | .historically i a, g, φ, h, hf | .always i a, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨I, hI, hf⟩ := bind_some hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env a _ h hx
    refine ⟨_, by simp only [form, hx', hI]; rfl, ?_⟩
    first
      | exact .prev _ ex
      | exact .next _ ex
      | exact .since _ (.top _) ex
      | exact .«until» _ (.top _) ex
      | exact .neg (.since _ (.top _) (.neg ex))
      | exact .neg (.«until» _ (.top _) (.neg ex))
  | .since sd i a b, g, φ, h, hf | .until sd i a b, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ha⟩, hb⟩ := h
    simp only [form, Option.bind_eq_bind] at hf
    obtain ⟨I, hI, hf⟩ := bind_some hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    obtain ⟨z, hz, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env a _ ha hx
    obtain ⟨z', hz', ez⟩ := formula_alpha env b _ hb hz
    refine ⟨_, by simp only [form, hx', hz', hI]; rfl, ?_⟩
    first
      | exact .since _ ex ez
      | exact .«until» _ ex ez
  | .type a _, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form] at hf ⊢
    exact formula_alpha env a _ h hf
  | .label _ a, g, φ, h, hf => by
    cases g <;> simp only [Efc.Form.alpha, Bool.false_eq_true] at h
    simp only [form] at hf ⊢
    exact formula_alpha env a _ h hf

theorem formula_alpha (env : List (ν × ν)) : ∀ (f g : Efc.F ν Unit) {φ : UFormula S.voc},
    Efc.F.alpha env f g = true → formula N f = some φ →
    ∃ ψ, formula N g = some ψ ∧ Alpha (envN N env) φ ψ
  | .mk f (), .mk g (), φ, h, hf => form_alpha env f g h hf

theorem conj_alpha (env : List (ν × ν)) : ∀ (fs gs : List (Efc.F ν Unit)) {φ : UFormula S.voc},
    Efc.F.alphaList env fs gs = true → conj N fs = some φ →
    ∃ ψ, conj N gs = some ψ ∧ Alpha (envN N env) φ ψ
  | [], [], φ, _, hf => by
    simp only [conj, Option.some.injEq] at hf; subst hf; exact ⟨_, rfl, .top _⟩
  | [f], [g], φ, h, hf => by
    simp only [Efc.F.alphaList, Bool.and_true] at h
    exact formula_alpha env f g h hf
  | f :: f2 :: fs, g :: g2 :: gs, φ, h, hf => by
    simp only [Efc.F.alphaList, Bool.and_eq_true] at h
    simp only [conj, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    obtain ⟨z, hz, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env f g h.1 hx
    obtain ⟨z', hz', ez⟩ := conj_alpha env (f2 :: fs) (g2 :: gs)
      (by simp only [Efc.F.alphaList, Bool.and_eq_true]; exact h.2) hz
    exact ⟨_, by simp only [conj, hx', hz']; rfl, .and ex ez⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [Efc.F.alphaList] at h
  | [_], _ :: _ :: _, _, h, _ | _ :: _ :: _, [_], _, h, _ => by simp [Efc.F.alphaList] at h

theorem disj_alpha (env : List (ν × ν)) : ∀ (fs gs : List (Efc.F ν Unit)) {φ : UFormula S.voc},
    Efc.F.alphaList env fs gs = true → disj N fs = some φ →
    ∃ ψ, disj N gs = some ψ ∧ Alpha (envN N env) φ ψ
  | [], [], φ, _, hf => by
    simp only [disj, Option.some.injEq] at hf; subst hf; exact ⟨_, rfl, .neg (.top _)⟩
  | [f], [g], φ, h, hf => by
    simp only [Efc.F.alphaList, Bool.and_true] at h
    exact formula_alpha env f g h hf
  | f :: f2 :: fs, g :: g2 :: gs, φ, h, hf => by
    simp only [Efc.F.alphaList, Bool.and_eq_true] at h
    simp only [disj, Option.bind_eq_bind] at hf
    obtain ⟨x, hx, hf⟩ := bind_some hf
    obtain ⟨z, hz, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨x', hx', ex⟩ := formula_alpha env f g h.1 hx
    obtain ⟨z', hz', ez⟩ := disj_alpha env (f2 :: fs) (g2 :: gs)
      (by simp only [Efc.F.alphaList, Bool.and_eq_true]; exact h.2) hz
    exact ⟨_, by simp only [disj, hx', hz']; rfl, .neg (.and (.neg ex) (.neg ez))⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [Efc.F.alphaList] at h
  | [_], _ :: _ :: _, _, h, _ | _ :: _ :: _, [_], _, h, _ => by simp [Efc.F.alphaList] at h
end

include hinj in
/-- **A result of `convertVars` that passes the check means what its input means.** -/
theorem convert_equiv {f g : Efc.F ν Unit} (h : Efc.F.alpha [] f g = true) {φ : UFormula S.voc}
    (hf : formula N f = some φ) : ∃ ψ, formula N g = some ψ ∧ Equiv φ ψ := by
  obtain ⟨ψ, hg, ha⟩ := formula_alpha hinj [] f g h hf
  exact ⟨ψ, hg, alpha_equiv ha⟩

end EnfflashVerified.Front
