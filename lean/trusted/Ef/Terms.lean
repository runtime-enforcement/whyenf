/-
  **Terms of the logic** (§2.2 of the paper): variables, functions, valuations, and the value of a term. Terms with a wrong
  number of arguments exist here; they have no value.
-/
import trusted.Ef.Traces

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

/-! ## Valuations and terms -/

/-- Valuations `v : 𝕍 ⇀ 𝔻`. -/
abbrev Val (Voc : Vocabulary) := Voc.𝕍 → Option Voc.𝔻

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

end Paper

