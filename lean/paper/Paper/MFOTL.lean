/-
  §2.2 Metric first-order temporal logic (main.tex l.517–628, Figure 1).
  Formulas, terms, `fv`, the abbreviations and `v, i ⊨_σ φ` are OneEF's (`../../trusted/Spec/Semantics.lean`). Here only what
  the paper's rules add: intervals by their bounds, substitution `φ[c/x]`, valuations with a domain (Algorithm 2), and a
  trace as what a formula is evaluated on.
-/
import Paper.Traces

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)

variable {Voc : Vocabulary}

/-! ## Intervals -/

/-- `[a, b]` for `a ≤ b ∈ ℕ ∪ {∞}`, as the paper writes it. -/
def _root_.Draft.Interval.icc (a : ℕ) (b : ℕ∞) (_ : (a : ℕ∞) ≤ b) : Interval := ⟨a, if b = ⊤ then none else some b.toNat⟩

/-- `[0, ∞)`, omitted from subscripts (l.558). -/
def _root_.Draft.Interval.univ : Interval := ⟨0, none⟩

/-! ## Valuations with a domain (Algorithm 2) and substitution -/

/-- `v[x ↦ d]`. -/
def _root_.Draft.Val.upd (v : Val Voc) (x : Voc.𝕍) (d : Voc.𝔻) : Val Voc := Function.update v x (some d)

/-- The empty valuation `∅`. -/
def _root_.Draft.Val.empty : Val Voc := fun _ => none

/-- `v` is defined on all of `X`. -/
def _root_.Draft.Val.Covers (v : Val Voc) (X : Set Voc.𝕍) : Prop := ∀ x ∈ X, (v x).isSome

mutual
/-- `t[c/x]`. -/
def _root_.Draft.Term.subst (c : Voc.𝕂) (x : Voc.𝕍) : Term Voc → Term Voc
  | .var y => if y = x then .const c else .var y
  | .const c' => .const c'
  | .app f ts => .app f (Draft.Term.substList c x ts)
def _root_.Draft.Term.substList (c : Voc.𝕂) (x : Voc.𝕍) : List (Term Voc) → List (Term Voc)
  | [] => []
  | t :: ts => Draft.Term.subst c x t :: Draft.Term.substList c x ts
end

/-- The variables of a list of terms (as in OneEF's `fv` of `e(t̄)`). -/
def _root_.Draft.Term.varsList (ts : List (Term Voc)) : Set Voc.𝕍 := {x | ∃ t ∈ ts, x ∈ t.vars Voc}

/-! ## What a formula is evaluated on -/

/-- An infinite trace as what a formula is evaluated on: its timestamps, and its events as pairs. -/
def _root_.EnfflashVerified.EfNew.Trace.toStr (σ : Trace Voc.toSignature) : Str Voc :=
  ⟨σ.τ, fun i => {p | ∃ ev ∈ σ.D i, p = (ev.e, ev.args)}⟩

/-- `σ[e ↦ φ]` (caption of Figure 1), as in OneEF's `let`: each `D_j` also has `e(v'(x̄))` for every `v'` with
    `v', j ⊨_σ φ` (`sat`). -/
def _root_.Draft.Str.extend (σ : Str Voc) (e : Voc.ℰ) (xs : List Voc.𝕍) (sat : (Voc.𝕍 → Voc.𝔻) → ℕ → Prop) : Str Voc :=
  ⟨σ.τ, fun j => σ.D j ∪ {ev | ∃ v', ev = (e, xs.map v') ∧ sat v' j}⟩

end Paper

namespace Draft.Formula
open EnfflashVerified.EfNew (Trace)
variable {Voc : Vocabulary}

/-- `φ[c/x]`: substitute the constant `c` for the free variable `x` (l.559). Undefined (`none`) on an aggregation with
    `x ∈ ḡ ∪ ȳ`, and on `x = c'` (as in the paper, where `=` has a variable on its left): there `x` occurs only in
    variable positions. -/
def subst (c : Voc.𝕂) (x : Voc.𝕍) : Formula Voc → Option (Formula Voc)
  | top => some top
  | pred e ts => some (pred e (Draft.Term.substList c x ts))
  | neg φ => neg <$> subst c x φ
  | and φ ψ => and <$> subst c x φ <*> subst c x ψ
  | ex y φ => if y = x then some (ex y φ) else ex y <$> subst c x φ
  | next I φ => next I <$> subst c x φ
  | prev I φ => prev I <$> subst c x φ
  | since I φ ψ => since I <$> subst c x φ <*> subst c x ψ
  | «until» I φ ψ => «until» I <$> subst c x φ <*> subst c x ψ
  | letin e xs φ ψ => letin e xs φ <$> subst c x ψ
  | agg ys ω ss gs φ => if x ∈ ys ∨ x ∈ gs then none else some (agg ys ω ss gs φ)
  | eq (.var y) c' => if y = x then none else some (eq (.var y) c')
  | eq t c' => some (eq (Draft.Term.subst c x t) c')
  | note h φ => note h <$> subst c x φ

/-- `v, i ⊨_σ φ` for a trace `σ`. Figure 1 defines it for infinite `σ` only. -/
def satTr (φ : Formula Voc) (σ : Trace Voc.toSignature) (v : Voc.𝕍 → Voc.𝔻) (i : ℕ) : Prop :=
  σ.length = ⊤ ∧ φ.sat σ.toStr v i

end Draft.Formula
