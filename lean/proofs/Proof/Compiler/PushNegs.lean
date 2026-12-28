/-
  `pushNegs`: `pushNegs true f` means `f`, `pushNegs false f` means `¬f`, on plain formulas,
  with no other free variables (`pushNegs_sound`).
-/
import Proof.Compiler.AcSimp3

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- `φ` with the polarity `p`. -/
def pol (p : Bool) (φ : UFormula S.voc) : UFormula S.voc := if p then φ else .neg φ

namespace Eqv
variable {φ ψ : UFormula S.voc}

theorem dneg (φ : UFormula S.voc) : Eqv (.neg (.neg φ)) φ :=
  ⟨fun _ _ _ => by simp [Draft.Formula.sat], by simp [Draft.Formula.fv]⟩

theorem flip (h : Eqv (.neg φ) ψ) : Eqv φ (.neg ψ) :=
  ⟨fun σ v i => by simp only [Draft.Formula.sat]; rw [h.1 σ v i]; simp [Draft.Formula.sat], by simpa [Draft.Formula.fv] using h.2⟩
end Eqv

/-- `g` is `f` with the polarity `p`. -/
def PN (N : Names Efc.TVar V) (p : Bool) (f g : Enf.TF) : Prop :=
  g.plain = true ∧ ∀ φ : UFormula S.voc, formula N f = some φ → ∃ φ', formula N g = some φ' ∧ Eqv (pol p φ) φ'

theorem conj_pn {p : Bool} : ∀ {fs gs : List Enf.TF}, List.Forall₂ (PN (S := S) N p) fs gs →
    ∀ {φ : UFormula S.voc}, conj N fs = some φ →
      ∃ ψ, (if p then conj N gs else disj N gs) = some ψ ∧ Eqv (pol p φ) ψ
  | [], [], .nil, φ, h => by
    cases h; cases p
    · exact ⟨_, rfl, Eqv.refl _⟩
    · exact ⟨_, rfl, Eqv.refl _⟩
  | [f], [g], .cons hfg .nil, φ, h => by
    obtain ⟨-, hfg⟩ := hfg
    obtain ⟨ψ, h', he⟩ := hfg φ h
    cases p <;> exact ⟨ψ, h', he⟩
  | f :: f2 :: fs, g :: g2 :: gs, .cons hfg hrest, φ, h => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := h
    obtain ⟨-, hfg⟩ := hfg
    obtain ⟨ψ1, k1, e1⟩ := hfg φ1 h1
    obtain ⟨ψ2, k2, e2⟩ := conj_pn hrest h2
    cases p
    · refine ⟨UFormula.or ψ1 ψ2, ?_, ?_⟩
      · simp only [if_false, Bool.false_eq_true] at k2 ⊢; simp [disj, k1, k2]
      · exact Eqv.neg (Eqv.and e1.flip e2.flip)
    · refine ⟨.and ψ1 ψ2, ?_, Eqv.and e1 e2⟩
      simp only [if_true] at k2 ⊢; simp [conj, k1, k2]
  | [_], _ :: _ :: _, .cons _ h, _, _ => by cases h
  | _ :: _ :: _, [_], .cons _ h, _, _ => by cases h

theorem disj_pn {p : Bool} : ∀ {fs gs : List Enf.TF}, List.Forall₂ (PN (S := S) N p) fs gs →
    ∀ {φ : UFormula S.voc}, disj N fs = some φ →
      ∃ ψ, (if p then disj N gs else conj N gs) = some ψ ∧ Eqv (pol p φ) ψ
  | [], [], .nil, φ, h => by
    cases h; cases p
    · exact ⟨_, rfl, (Eqv.dneg _)⟩
    · exact ⟨_, rfl, Eqv.refl _⟩
  | [f], [g], .cons hfg .nil, φ, h => by
    obtain ⟨-, hfg⟩ := hfg
    obtain ⟨ψ, h', he⟩ := hfg φ h
    cases p <;> exact ⟨ψ, h', he⟩
  | f :: f2 :: fs, g :: g2 :: gs, .cons hfg hrest, φ, h => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := h
    obtain ⟨-, hfg⟩ := hfg
    obtain ⟨ψ1, k1, e1⟩ := hfg φ1 h1
    obtain ⟨ψ2, k2, e2⟩ := disj_pn hrest h2
    cases p
    · refine ⟨.and ψ1 ψ2, ?_, (Eqv.dneg _).trans (Eqv.and e1 e2)⟩
      simp only [if_false, Bool.false_eq_true] at k2 ⊢; simp [conj, k1, k2]
    · refine ⟨UFormula.or ψ1 ψ2, ?_, Eqv.or e1 e2⟩
      simp only [if_true] at k2 ⊢; simp [disj, k1, k2]
  | [_], _ :: _ :: _, .cons _ h, _, _ => by cases h
  | _ :: _ :: _, [_], .cons _ h, _, _ => by cases h

theorem plainList_pn {p : Bool} : ∀ {fs gs : List Enf.TF}, List.Forall₂ (PN (S := S) N p) fs gs →
    Efc.F.plainList gs = true
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hfg hrest => by
    simp only [Efc.F.plainList, Bool.and_eq_true]; exact ⟨hfg.1, plainList_pn hrest⟩

/-- A unary connective that commutes with the polarity only through a negation outside. -/
theorem pn_un {p : Bool} {g g' : Enf.TF} {k : Enf.TF → Efc.Form Efc.TVar Unit}
    {K : UFormula S.voc → UFormula S.voc} (u u' : Unit)
    (hk : ∀ a, (k a).plain = a.plain) (hK : ∀ a, form N (k a) = (formula N a).bind fun φ => some (K φ))
    (hc : ∀ {φ φ'}, Eqv φ φ' → Eqv (K φ) (K φ'))
    (ih : PN (S := S) N true g g') :
    PN (S := S) N p (.mk (k g) u) (.mk (if p then k g' else .neg (.mk (k g') u')) u) := by
  refine ⟨by cases p <;> simpa [Efc.F.plain, Efc.Form.plain, hk] using ih.1, fun φ hφ => ?_⟩
  simp only [formula, hK, Option.bind_eq_some_iff, Option.some.injEq] at hφ
  obtain ⟨φg, hφg, rfl⟩ := hφ
  obtain ⟨φ', h', he⟩ := ih.2 φg hφg
  cases p
  · exact ⟨_, by simp [formula, form, hK, h'], Eqv.neg (hc he)⟩
  · exact ⟨_, by simp [formula, hK, h'], hc he⟩

theorem pn_bin {p : Bool} {g g' h h' : Enf.TF} {k : Enf.TF → Enf.TF → Efc.Form Efc.TVar Unit}
    {K : UFormula S.voc → UFormula S.voc → UFormula S.voc} (u u' : Unit)
    (hk : ∀ a b, (k a b).plain = (a.plain && b.plain))
    (hK : ∀ a b, form N (k a b) = (formula N a).bind fun φ => (formula N b).bind fun ψ => some (K φ ψ))
    (hc : ∀ {φ φ' ψ ψ'}, Eqv φ φ' → Eqv ψ ψ' → Eqv (K φ ψ) (K φ' ψ'))
    (ih1 : PN (S := S) N true g g') (ih2 : PN (S := S) N true h h') :
    PN (S := S) N p (.mk (k g h) u) (.mk (if p then k g' h' else .neg (.mk (k g' h') u')) u) := by
  refine ⟨by cases p <;> simp [Efc.F.plain, Efc.Form.plain, hk, ih1.1, ih2.1], fun φ hφ => ?_⟩
  simp only [formula, hK, Option.bind_eq_some_iff, Option.some.injEq] at hφ
  obtain ⟨φg, hφg, φh, hφh, rfl⟩ := hφ
  obtain ⟨φ', k1, e1⟩ := ih1.2 φg hφg
  obtain ⟨ψ', k2, e2⟩ := ih2.2 φh hφh
  cases p
  · exact ⟨_, by simp [formula, form, hK, k1, k2], Eqv.neg (hc e1 e2)⟩
  · exact ⟨_, by simp [formula, hK, k1, k2], hc e1 e2⟩

mutual
theorem pushNegs_sound : ∀ (f : Enf.TF) (p : Bool), f.plain = true → PN (S := S) N p f (Efc.pushNegs p f)
  | .mk g u, p, hp => pushNegsCore_sound g u p hp

theorem pushNegsCore_sound : ∀ (g : Efc.Form Efc.TVar Unit) (u : Unit) (p : Bool), g.plain = true →
    PN (S := S) N p (.mk g u) (Efc.pushNegs p (.mk g u))
  | .TT, u, p, _ => by
    refine ⟨by cases p <;> rfl, fun φ hφ => ?_⟩
    cases hφ; cases p
    · exact ⟨_, rfl, Eqv.refl _⟩
    · exact ⟨_, rfl, Eqv.refl _⟩
  | .FF, u, p, _ => by
    refine ⟨by cases p <;> rfl, fun φ hφ => ?_⟩
    cases hφ; cases p
    · exact ⟨_, rfl, Eqv.dneg _⟩
    · exact ⟨_, rfl, Eqv.refl _⟩
  | .eqConst t d, u, p, _ => by
    refine ⟨by cases p <;> rfl, fun φ hφ => ?_⟩
    cases p
    · exact ⟨_, by simp [Efc.pushNegs, formula, form] at hφ ⊢; rw [hφ]; rfl, Eqv.refl _⟩
    · exact ⟨_, hφ, Eqv.refl _⟩
  | .pred r ts, u, p, _ => by
    refine ⟨by cases p <;> rfl, fun φ hφ => ?_⟩
    cases p
    · exact ⟨_, by simp [Efc.pushNegs, formula, form] at hφ ⊢; rw [hφ]; rfl, Eqv.refl _⟩
    · exact ⟨_, hφ, Eqv.refl _⟩
  | .pred' .., _, _, hp => by simp [Efc.Form.plain] at hp
  | .flet .., _, _, hp | .flet' .., _, _, hp | .agg .., _, _, hp | .top .., _, _, hp => by
    simp [Efc.Form.plain] at hp
  | .neg g, u, p, hp => by
    have ih := pushNegs_sound g (!p) hp
    refine ⟨by have := ih.1; rw [plain_form] at this; simpa [Efc.pushNegs, Efc.F.plain, Efc.F.form] using this,
      fun φ hφ => ?_⟩
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φg, hφg, rfl⟩ := hφ
    obtain ⟨φ', h', he⟩ := ih.2 φg hφg
    refine ⟨φ', by simp only [Efc.pushNegs]; rw [formula_mk, ← formula_form]; exact h', ?_⟩
    cases p
    · exact (Eqv.dneg _).trans he
    · exact he
  | .and s gs, u, p, hp => by
    have ih := pushNegsList_sound gs p hp
    refine ⟨by cases p <;> simpa [Efc.pushNegs, Efc.F.plain, Efc.Form.plain] using plainList_pn ih, fun φ hφ => ?_⟩
    obtain ⟨ψ, h', he⟩ := conj_pn ih hφ
    refine ⟨ψ, ?_, he⟩
    cases p <;> simpa [Efc.pushNegs, formula, form] using h'
  | .or s gs, u, p, hp => by
    have ih := pushNegsList_sound gs p hp
    refine ⟨by cases p <;> simpa [Efc.pushNegs, Efc.F.plain, Efc.Form.plain] using plainList_pn ih, fun φ hφ => ?_⟩
    obtain ⟨ψ, h', he⟩ := disj_pn ih hφ
    refine ⟨ψ, ?_, he⟩
    cases p <;> simpa [Efc.pushNegs, formula, form] using h'
  | .imp s g h, u, p, hp => by
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    have i1 := pushNegs_sound g true hp.1
    have i2 := pushNegs_sound h p hp.2
    have i2' := pushNegs_sound h true hp.2
    refine ⟨by cases p <;> simp [Efc.pushNegs, Efc.F.plain, Efc.Form.plain, Efc.F.plainList, i1.1, i2.1],
      fun φ hφ => ?_⟩
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φg, hφg, φh, hφh, rfl⟩ := hφ
    obtain ⟨φ', k1, e1⟩ := i1.2 φg hφg
    cases p
    · obtain ⟨ψ', k2, e2⟩ := i2.2 φh hφh
      exact ⟨_, by simp [Efc.pushNegs, formula, form, conj, k1, k2], (Eqv.dneg _).trans (Eqv.and e1 e2)⟩
    · obtain ⟨ψ', k2, e2⟩ := i2'.2 φh hφh
      exact ⟨_, by simp [Efc.pushNegs, formula, form, k1, k2], Eqv.imp e1 e2⟩
  | .exists x g, u, p, hp => by
    simpa [Efc.pushNegs] using pn_un (k := .exists x) (K := .ex (N.var x)) (p := p) u g.info
      (fun _ => rfl) (fun _ => rfl) (Eqv.ex _) (pushNegs_sound g true hp)
  | .forall x g, u, p, hp => by
    simpa [Efc.pushNegs] using pn_un (k := .forall x) (K := UFormula.all (N.var x)) (p := p) u g.info
      (fun _ => rfl) (fun _ => rfl) (Eqv.all _) (pushNegs_sound g true hp)
  | .prev i g, u, p, hp => by
    refine ⟨?_, fun φ hφ => ?_⟩
    · have := (pushNegs_sound g true hp).1
      cases p <;> simpa [Efc.pushNegs, Efc.F.plain, Efc.Form.plain] using this
    · simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
      obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
      obtain ⟨φ', h', he⟩ := (pushNegs_sound g true hp).2 φg hφg
      cases p
      · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h'], Eqv.neg (Eqv.prev I he)⟩
      · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h'], Eqv.prev I he⟩
  | .next i g, u, p, hp => by
    refine ⟨?_, fun φ hφ => ?_⟩
    · have := (pushNegs_sound g true hp).1
      cases p <;> simpa [Efc.pushNegs, Efc.F.plain, Efc.Form.plain] using this
    · simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
      obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
      obtain ⟨φ', h', he⟩ := (pushNegs_sound g true hp).2 φg hφg
      cases p
      · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h'], Eqv.neg (Eqv.next I he)⟩
      · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h'], Eqv.next I he⟩
  | .once i g, u, p, hp => by
    refine ⟨?_, fun φ hφ => ?_⟩
    · have := (pushNegs_sound g true hp).1
      cases p <;> simpa [Efc.pushNegs, Efc.F.plain, Efc.Form.plain] using this
    · simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
      obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
      obtain ⟨φ', h', he⟩ := (pushNegs_sound g true hp).2 φg hφg
      cases p
      · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h'], Eqv.neg (Eqv.once I he)⟩
      · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h'], Eqv.once I he⟩
  | .eventually i g, u, p, hp => by
    have i1 := pushNegs_sound g p hp
    refine ⟨by cases p <;> simpa [Efc.pushNegs, Efc.F.plain, Efc.Form.plain] using i1.1, fun φ hφ => ?_⟩
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    obtain ⟨φ', h', he⟩ := i1.2 φg hφg
    cases p
    · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h', UFormula.alwaysI], Eqv.neg (Eqv.eventually I he.flip)⟩
    · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h'], Eqv.eventually I he⟩
  | .historically i g, u, p, hp => by
    -- `historically i g` becomes `¬once i ¬g`
    have i1 := pushNegs_sound g false hp
    refine ⟨by cases p <;> simpa [Efc.pushNegs, Efc.F.plain, Efc.Form.plain] using i1.1, fun φ hφ => ?_⟩
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    obtain ⟨φ', h', he⟩ := i1.2 φg hφg
    cases p
    · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h'], (Eqv.dneg _).trans (Eqv.once I he)⟩
    · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h', UFormula.historically], Eqv.neg (Eqv.once I he)⟩
  | .always i g, u, p, hp => by
    have i1 := pushNegs_sound g p hp
    refine ⟨by cases p <;> simpa [Efc.pushNegs, Efc.F.plain, Efc.Form.plain] using i1.1, fun φ hφ => ?_⟩
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    obtain ⟨φ', h', he⟩ := i1.2 φg hφg
    cases p
    · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h'], (Eqv.dneg _).trans (Eqv.eventually I he)⟩
    · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, h'], Eqv.alwaysI I he⟩
  | .since s i g h, u, p, hp => by
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    have i1 := pushNegs_sound g true hp.1
    have i2 := pushNegs_sound h true hp.2
    refine ⟨by cases p <;> simp [Efc.pushNegs, Efc.F.plain, Efc.Form.plain, i1.1, i2.1], fun φ hφ => ?_⟩
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, φh, hφh, rfl⟩ := hφ
    obtain ⟨φ', k1, e1⟩ := i1.2 φg hφg
    obtain ⟨ψ', k2, e2⟩ := i2.2 φh hφh
    cases p
    · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, k1, k2], Eqv.neg (Eqv.since I e1 e2)⟩
    · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, k1, k2], Eqv.since I e1 e2⟩
  | .until s i g h, u, p, hp => by
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    have i1 := pushNegs_sound g true hp.1
    have i2 := pushNegs_sound h true hp.2
    refine ⟨by cases p <;> simp [Efc.pushNegs, Efc.F.plain, Efc.Form.plain, i1.1, i2.1], fun φ hφ => ?_⟩
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, φh, hφh, rfl⟩ := hφ
    obtain ⟨φ', k1, e1⟩ := i1.2 φg hφg
    obtain ⟨ψ', k2, e2⟩ := i2.2 φh hφh
    cases p
    · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, k1, k2], Eqv.neg (Eqv.«until» I e1 e2)⟩
    · exact ⟨_, by simp [Efc.pushNegs, formula, form, hI, k1, k2], Eqv.«until» I e1 e2⟩
  | .type g ty, u, p, hp => by
    have i1 := pushNegs_sound g p hp
    refine ⟨by cases p <;> simpa [Efc.pushNegs, Efc.F.plain, Efc.Form.plain] using i1.1, fun φ hφ => ?_⟩
    simp only [formula, form] at hφ
    obtain ⟨φ', h', he⟩ := i1.2 φ hφ
    exact ⟨φ', by cases p <;> simpa [Efc.pushNegs, formula, form] using h', he⟩
  | .label l g, u, p, hp => by
    have i1 := pushNegs_sound g p hp
    refine ⟨by simpa [Efc.pushNegs, Efc.F.plain, Efc.Form.plain] using i1.1, fun φ hφ => ?_⟩
    simp only [formula, form] at hφ
    obtain ⟨φ', h', he⟩ := i1.2 φ hφ
    exact ⟨φ', by simpa [Efc.pushNegs, formula, form] using h', he⟩

theorem pushNegsList_sound : ∀ (gs : List Enf.TF) (p : Bool), Efc.F.plainList gs = true →
    List.Forall₂ (PN (S := S) N p) gs (Efc.pushNegsList p gs)
  | [], p, _ => .nil
  | g :: gs, p, hp => by
    simp only [Efc.F.plainList, Bool.and_eq_true] at hp
    exact .cons (pushNegs_sound g p hp.1) (pushNegsList_sound gs p hp.2)
end

end EnfflashVerified
