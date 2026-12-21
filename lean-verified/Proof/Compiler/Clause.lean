/-
  C1, second step: the guards of a trigger (`Efc.EF.decompose`). An `.ef` clause holds when
  one of its conjunctions of patterns does (or it has none) and its filter does
  (`EHolds`); a trigger holds when one of its conjunctions of guards does (or it has none) and
  its filter does (`THolds`). A trigger implies its clause (`triggerToClause_weaker`): a
  pattern drops the arguments of a guard that are not variables or constants.
-/
import Proof.Compiler.Filter

namespace EnfflashVerified
open Paper Efc

variable {V : Type} {S : EnfflashCore.Sem V} (M : EFNames V)

/-- An argument of a pattern matches a value. -/
def PAMatch (v : Val S.voc) : EF.PA → V → Prop
  | .var x, d => v (M.var x) = some d
  | .lit c, d => d = M.val c
  | .wild, _ => True

/-- A pattern holds. -/
def GPHolds (σ : Str S.voc.toSignature) (v : Val S.voc) (i : ℕ) : EF.GP → Prop
  | .event ep => ∃ ev ∈ σ.D i, ev.e = M.rel ep.name ∧ List.Forall₂ (PAMatch M v) ep.args ev.args
  | .eqConst x c => v (M.var x) = some (M.val c)

/-- An `.ef` clause holds. -/
def EHolds (σ : Str S.voc.toSignature) (v : Val S.voc) (i : ℕ) (c : EF.EClause) : Prop :=
  (c.patterns = [] ∨ ∃ g ∈ c.patterns, ∀ p ∈ g, GPHolds M σ v i p) ∧ (feF M c.filter).sat σ v i

variable {N : Names Efc.TVar V}

/-- A trigger holds. -/
def THolds (N : Names Efc.TVar V) (σ : Str S.voc.toSignature) (v : Val S.voc) (i : ℕ)
    (t : Efc.Enf.Trigger) : Prop :=
  (t.guards = [] ∨ ∃ g ∈ t.guards, ∀ f ∈ g, ∃ φ, formula (S := S) N f = some φ ∧ φ.sat σ v i) ∧
    ∃ φ, formula (S := S) N t.filter = some φ ∧ φ.sat σ v i

variable {M} (hC : Compat M N)
include hC

theorem evalList_match (v : Val S.voc) :
    ∀ (ts : List Efc.Enf.TT) (ds : List V), Term.evalList v (terms (S := S) N ts) = some ds →
      List.Forall₂ (PAMatch M v) (ts.map EF.termToPA) ds
  | [], ds, h => by simp only [terms, Term.evalList, Option.some.injEq] at h; subst h; exact .nil
  | t :: ts, ds, h => by
    simp only [terms, Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds', rfl⟩ := h
    refine .cons ?_ (evalList_match v ts ds' hds')
    cases t with
    | var x => simpa [EF.termToPA, PAMatch, term, Term.eval, hC.var] using hd
    | const c => simp only [term, Term.eval, Option.some.injEq] at hd; simp [EF.termToPA, PAMatch, hC.val, hd]
    | app f us => simp [EF.termToPA, PAMatch]

theorem guard_pattern {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ} {f : Efc.Enf.TF} {p : EF.GP}
    (h : EF.guardToPattern f = .ok p) {φ : UFormula S.voc} (hφ : formula N f = some φ)
    (hs : φ.sat σ v i) : GPHolds M σ v i p := by
  obtain ⟨g, u⟩ := f
  simp only [formula] at hφ
  simp only [EF.guardToPattern] at h
  split at h
  · rename_i nm args hg
    change g = _ at hg; subst hg
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.some.injEq] at hφ; subst hφ
    obtain ⟨ds, hds, ev, hev, he, ha⟩ := hs
    refine ⟨ev, hev, by rw [he]; exact (hC.rel nm).symm, ?_⟩
    rw [ha]; exact evalList_match hC v args ds hds
  · rename_i x c hg
    change g = _ at hg; subst hg
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, term, Option.some.injEq] at hφ; subst hφ
    simpa [GPHolds, UFormula.sat, Term.eval, hC.var, hC.val] using hs
  · cases h

omit hC in
theorem bind_ok' {α β ε : Type} {x : Except ε α} {g : α → Except ε β} {b : β}
    (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

omit hC in
theorem f2_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil, _, hx => absurd hx (List.not_mem_nil)
  | _, _, .cons hxy h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hxy⟩
    · obtain ⟨y, hy, h'⟩ := f2_left h x hx; exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩

omit hC in
theorem f2_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, _, hy => absurd hy (List.not_mem_nil)
  | _, _, .cons hxy h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hxy⟩
    · obtain ⟨x, hx, h'⟩ := f2_right h y hy; exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩

omit hC in
theorem mapM_forall2 {α β ε : Type} (f : α → Except ε β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → List.Forall₂ (fun x y => f x = .ok y) xs ys
  | [], ys, h => by simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := bind_ok' h
    obtain ⟨b, hb, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact .cons ha (mapM_forall2 f hb)

omit hC in
theorem decompose_ok {gs : List (List Efc.Enf.TF)} {ps : List (List EF.GP)} (h : EF.decompose gs = .ok ps) :
    List.Forall₂ (List.Forall₂ fun f p => EF.guardToPattern f = .ok p) gs ps :=
  (mapM_forall2 _ h).imp fun _ _ h' => mapM_forall2 _ h'

/-- **A trigger implies its `.ef` clause.** -/
theorem triggerToClause_weaker {σ : Str S.voc.toSignature} (hσ : CmpOk M N σ) {t : Efc.Enf.Trigger}
    {c : EF.EClause} (h : EF.triggerToClause t = .ok c) (v : Val S.voc) (i : ℕ)
    (hs : THolds N σ v i t) : EHolds M σ v i c := by
  cases hw : EF.filterWeaker true t.filter with
  | false =>
    simp only [EF.triggerToClause, hw, Bool.not_false, if_true] at h
    cases h
  | true =>
  simp only [EF.triggerToClause, hw, Bool.not_true] at h
  obtain ⟨u, -, h⟩ := bind_ok' h
  obtain ⟨ps, hps, h⟩ := bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  obtain ⟨hg, φ, hφ, hfs⟩ := hs
  refine ⟨?_, filterOf_weaker hC hσ hw hφ v i hfs⟩
  have hF := decompose_ok hps
  rcases hg with hg | ⟨g, hg, hall⟩
  · left; rw [hg] at hF; cases hF; rfl
  · right
    obtain ⟨p, hp, hgp⟩ := f2_left hF g hg
    refine ⟨p, hp, fun q hq => ?_⟩
    obtain ⟨f, hf, hfq⟩ := f2_right hgp q hq
    obtain ⟨ψ, hψ, hψs⟩ := hall f hf
    exact guard_pattern hC hfq hψ hψs

end EnfflashVerified
