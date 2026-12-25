/-
  **Metric first-order temporal logic** (§2.2 and Figure 1 of the paper). The differences:
  * two additions: `until`, which the compiler accepts and the paper leaves out, and `t = c` for any
    term `t`, where the paper has `x = c`;
  * formulas are evaluated on infinite traces only, in the paper on finite ones too;
  * terms and formulas with a wrong number of arguments exist here. Such a term has no value, and such
    an event or aggregation is false.
-/
import trusted.Traces

namespace Paper

/-- The fixed vocabulary of MFOTL (§2.2): variables `𝕍`, function symbols
    `𝔽` with arity `ι` and interpretation `f̂ : 𝔻^{ι(f)} → 𝔻`, aggregation
    operator symbols `Ω` with arity `ι' : Ω → ℕ²` and interpretation `ω̂` mapping
    finite multisets over `𝔻ⁿ` to finite subsets of `𝔻ᵐ`, where `ι'(ω) = (n, m)`. -/
structure Vocabulary extends Signature where
  𝕍 : Type
  [decV : DecidableEq 𝕍]
  𝔽 : Type
  ιF : 𝔽 → ℕ
  fhat : (f : 𝔽) → (Fin (ιF f) → 𝔻) → 𝔻
  Ω : Type
  ι' : Ω → ℕ × ℕ
  ωhat : (ω : Ω) → Multiset (Fin (ι' ω).1 → 𝔻) → Finset (Fin (ι' ω).2 → 𝔻)

attribute [instance] Vocabulary.decV

variable {Voc : Vocabulary}

/-! ## Intervals, valuations and terms -/

/-- `𝕀`: the non-empty intervals of `ℕ`. -/
def Interval : Type := {I : Set ℕ // I.Nonempty ∧ I.OrdConnected}

instance : Membership ℕ Interval := ⟨fun I n => n ∈ I.1⟩

/-- `[a, b]` for `a ≤ b ∈ ℕ ∪ {∞}`. -/
def Interval.icc (a : ℕ) (b : ℕ∞) (h : (a : ℕ∞) ≤ b) : Interval :=
  ⟨{n | a ≤ n ∧ (n : ℕ∞) ≤ b}, ⟨a, le_rfl, h⟩, ⟨by
    intro x hx y hy z hz
    exact ⟨hx.1.trans hz.1, (Nat.cast_le.2 hz.2).trans hy.2⟩⟩⟩

/-- Valuations `v : 𝕍 ⇀ 𝔻`. -/
abbrev Val (Voc : Vocabulary) := Voc.𝕍 → Option Voc.𝔻

/-- `v[x ↦ d]`. -/
def Val.upd (v : Val Voc) (x : Voc.𝕍) (d : Voc.𝔻) : Val Voc := Function.update v x (some d)

/-- The empty valuation `∅`. -/
def Val.empty : Val Voc := fun _ => none

/-- Terms `t ::= x ∣ c ∣ f(t̄)`. -/
inductive Term (Voc : Vocabulary) where
  | var : Voc.𝕍 → Term Voc
  | const : Voc.𝔻 → Term Voc
  | app : Voc.𝔽 → List (Term Voc) → Term Voc

/-- Read a list of exactly `n` values as a tuple in `𝔻ⁿ`. -/
def toVec {α : Type} (n : ℕ) (l : List α) : Option (Fin n → α) :=
  if h : l.length = n then some (fun i => l[i.1]'(h ▸ i.2)) else none

mutual
/-- `⟦t⟧_v`: `⟦x⟧_v = v(x)`, `⟦c⟧_v = c`, `⟦f(t̄)⟧_v = f̂(⟦t̄⟧_v)`.
    Undefined (`none`) if `v` is undefined on a variable of `t`, or if `f` is
    applied to a wrong number of arguments. -/
def Term.eval (v : Val Voc) : Term Voc → Option Voc.𝔻
  | .var x => v x
  | .const c => some c
  | .app f ts => do
      let ds ← Term.evalList v ts
      let a ← toVec (Voc.ιF f) ds
      pure (Voc.fhat f a)
/-- `⟦t̄⟧_v`. -/
def Term.evalList (v : Val Voc) : List (Term Voc) → Option (List Voc.𝔻)
  | [] => some []
  | t :: ts => do
      let d ← Term.eval v t
      let ds ← Term.evalList v ts
      pure (d :: ds)
end

mutual
/-- Variables of a term. -/
def Term.vars : Term Voc → Set Voc.𝕍
  | .var x => {x}
  | .const _ => ∅
  | .app _ ts => Term.varsList ts
def Term.varsList : List (Term Voc) → Set Voc.𝕍
  | [] => ∅
  | t :: ts => Term.vars t ∪ Term.varsList ts
end

/-! ## What a formula is evaluated on -/

/-- What a formula is evaluated on: an infinite sequence of timestamps and databases, which may be
    infinite, as those of `σ[e ↦ φ]` can be. `Trace.toStr` makes one from an infinite trace. (Figure 1
    also covers finite traces, where `○φ` is false at the last time-point.) -/
structure Str (Sig : Signature) where
  τ : ℕ → ℕ
  D : ℕ → DB Sig

/-- An infinite trace as a `Str`. -/
def Trace.toStr {Sig : Signature} (σ : Trace Sig) : Str Sig := ⟨σ.τ, σ.D⟩

/-- `v` is defined on all of `X` (Figure 1 is given for valuations "whose
    domain includes" the free variables). -/
def Val.Covers (v : Val Voc) (X : Set Voc.𝕍) : Prop := ∀ x ∈ X, (v x).isSome

/-- `σ[e ↦ φ]` (caption of Figure 1): extends each `D_j` with
    `{e(⟦x̄⟧_{v'}) ∣ v', j ⊨_σ φ}`.  `sat` stands for `v', j ⊨_σ φ` and `fvφ` for
    `fv(φ)`: as everywhere in Figure 1, `v'` ranges over the valuations whose
    domain includes `fv(φ)`. -/
def Str.extend (σ : Str Voc.toSignature) (e : Voc.ℰ) (xs : List Voc.𝕍) (fvφ : Set Voc.𝕍)
    (sat : Val Voc → ℕ → Prop) : Str Voc.toSignature where
  τ := σ.τ
  D := fun j => σ.D j ∪
    {ev | ev.e = e ∧ ∃ v' : Val Voc, v'.Covers fvφ ∧ xs.map v' = ev.args.map some ∧ sat v' j}

end Paper

namespace EnfflashVerified
open Paper

variable {Voc : Vocabulary}

/-! ## Formulas and satisfaction -/

inductive UFormula (Voc : Vocabulary) where
  | top : UFormula Voc
  | pred : Voc.ℰ → List (Term Voc) → UFormula Voc
  | neg : UFormula Voc → UFormula Voc
  | and : UFormula Voc → UFormula Voc → UFormula Voc
  | ex : Voc.𝕍 → UFormula Voc → UFormula Voc
  | next : Interval → UFormula Voc → UFormula Voc
  | prev : Interval → UFormula Voc → UFormula Voc
  | since : Interval → UFormula Voc → UFormula Voc → UFormula Voc
  | «until» : Interval → UFormula Voc → UFormula Voc → UFormula Voc
  | letin : Voc.ℰ → List Voc.𝕍 → UFormula Voc → UFormula Voc → UFormula Voc
  | agg : List Voc.𝕍 → Voc.Ω → List (Term Voc) → List Voc.𝕍 → UFormula Voc → UFormula Voc
  /-- `t = c`: the paper has it for variables `t` only; the compiler writes comparisons so,
      as `lt(x, y) = 1`. -/
  | eq : Term Voc → Voc.𝔻 → UFormula Voc

namespace UFormula

/-- The free variables, as in the paper. -/
def fv : UFormula Voc → Set Voc.𝕍
  | top => ∅
  | pred _ ts => Term.varsList ts
  | neg φ => fv φ
  | and φ ψ => fv φ ∪ fv ψ
  | ex x φ => fv φ \ {x}
  | next _ φ => fv φ
  | prev _ φ => fv φ
  | since _ φ ψ => fv φ ∪ fv ψ
  | «until» _ φ ψ => fv φ ∪ fv ψ
  | letin _ _ _ ψ => fv ψ
  | agg ys _ _ gs _ => {x | x ∈ gs} ∪ {x | x ∈ ys}
  | eq t _ => Term.vars t

/-- `v, i ⊨_σ φ`: Figure 1 of the paper on infinite traces, with `until`. -/
def sat : UFormula Voc → Str Voc.toSignature → Val Voc → ℕ → Prop
  | .top, _, _, _ => True
  | .pred e ts, σ, v, i =>
      ∃ ds, Term.evalList v ts = some ds ∧ ∃ ev ∈ σ.D i, ev.e = e ∧ ev.args = ds
  | .neg φ, σ, v, i => ¬ φ.sat σ v i
  | .and φ ψ, σ, v, i => φ.sat σ v i ∧ ψ.sat σ v i
  | .ex x φ, σ, v, i => ∃ d, φ.sat σ (v.upd x d) i
  | .next I φ, σ, v, i => φ.sat σ v (i + 1) ∧ σ.τ (i + 1) - σ.τ i ∈ I
  | .prev I φ, σ, v, i => i > 0 ∧ φ.sat σ v (i - 1) ∧ σ.τ i - σ.τ (i - 1) ∈ I
  | .since I φ ψ, σ, v, i =>
      ∃ j ≤ i, σ.τ i - σ.τ j ∈ I ∧ ψ.sat σ v j ∧ ∀ k, j < k → k ≤ i → φ.sat σ v k
  | .«until» I φ ψ, σ, v, i =>
      ∃ j ≥ i, σ.τ j - σ.τ i ∈ I ∧ ψ.sat σ v j ∧ ∀ k, i ≤ k → k < j → φ.sat σ v k
  | .letin e xs φ ψ, σ, v, i => ψ.sat (σ.extend e xs φ.fv (fun v' j => φ.sat σ v' j)) v i
  | .agg ys ω ss gs φ, σ, v, i =>
      let 𝒢 := {v' : Val Voc | (∀ x, (v' x).isSome ↔ x ∈ φ.fv) ∧
                  gs.map v' = gs.map v ∧ φ.sat σ v' i}
      𝒢.Nonempty ∧ ∃ h𝒢 : 𝒢.Finite, ∃ M : Multiset (Fin (Voc.ι' ω).1 → Voc.𝔻),
        M.map some = h𝒢.toFinset.val.map (fun v' => (Term.evalList v' ss).bind (toVec _)) ∧
        ∃ y, ((ys.map v).mapM id).bind (toVec _) = some y ∧ y ∈ Voc.ωhat ω M
  | .eq t c, _, v, _ => Term.eval v t = some c

/-- `v, i ⊨_σ φ` on a trace, which must be infinite. -/
def satTr (φ : UFormula Voc) (σ : Trace Voc.toSignature) (v : Val Voc) (i : ℕ) : Prop :=
  σ.length = ⊤ ∧ φ.sat σ.toStr v i

end UFormula

end EnfflashVerified
