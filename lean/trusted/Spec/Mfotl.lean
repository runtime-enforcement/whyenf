/-
  **MFOTL**: what formulas are written with (§1 of OneEF), terms, intervals and formulas, with the abbreviations
  and the formulas of the paper's grammar (§2, Figure 1). Without Mathlib, so that the tool's parsers need no more.
  The text is the approved one (OneEF), cut by whole lines (alice/one/layout.py); see OneEF for the departures.
-/

set_option autoImplicit false
/-- `ℕ` as in Mathlib (this file does not import it). -/
local notation "ℕ" => Nat

namespace Draft

/-! # §1 The vocabulary -/

/-- What formulas and programs are written with: names of events `ℰ` (EF also names its tables and lets in `ℰ`, since
    Algorithm 2 interprets all of them by one `R : ℰ ⇀ 𝒫(𝔻*)`), variables `𝕍`, function symbols `𝔽`, aggregation
    operators `Ω`, and constants `𝕂`.
    DEPARTURE (V3): constants are written in `𝕂` and have a value in `𝔻`; the paper writes values (`𝕂 = 𝔻`). The tool's
    parser writes 64-bit integers, floats, strings and truth values, which are not yet values of the engine. -/
structure Names where
  ℰ : Type
  𝕍 : Type
  𝔽 : Type
  Ω : Type
  𝕂 : Type
/-! # §2 Terms and formulas (Figure 1) -/

/-- Terms `t ::= x ∣ c ∣ f(t̄)`. -/
inductive Term (L : Names) where
  | var (x : L.𝕍)
  | const (c : L.𝕂)
  | app (f : L.𝔽) (ts : List (Term L))

/-- `[a, b]` with `b ∈ ℕ ∪ {∞}` (`none` is `∞`).
    DEPARTURE (F4): written by its bounds, as the parser gives it; the paper's `𝕀` are the same sets, and they are
    non-empty (`a ≤ b`), which `IsMFOTL` asks. -/
structure Interval where
  lo : ℕ
  hi : Option ℕ

instance : Membership ℕ Interval := ⟨fun I n => I.lo ≤ n ∧ ∀ h ∈ I.hi, n ≤ h⟩

/-- MFOTL formulas (l.541).
    DEPARTURE (F1): `φ U_I ψ` instead of `◇_I φ`, which is `⊤ U_I φ` (below), with the meaning of Figure 1. The tool
      enforces policies with `U`; `IsMFOTL` keeps the paper's grammar.
    DEPARTURE (F2): `t = c` instead of `x = c`: the parser writes conditions such as `x < y` as `lt(x, y) = 1`.
    DEPARTURE (F3): `note`: a hint for the compiler (a label, a type), with no meaning. -/
inductive Formula (L : Names) where
  | top
  | pred (e : L.ℰ) (ts : List (Term L))
  | neg (φ : Formula L)
  | and (φ ψ : Formula L)
  | ex (x : L.𝕍) (φ : Formula L)
  | next (I : Interval) (φ : Formula L)
  | prev (I : Interval) (φ : Formula L)
  | since (I : Interval) (φ ψ : Formula L)
  | «until» (I : Interval) (φ ψ : Formula L)
  | letin (e : L.ℰ) (xs : List L.𝕍) (φ ψ : Formula L)
  | agg (ys : List L.𝕍) (ω : L.Ω) (ts : List (Term L)) (gs : List L.𝕍) (φ : Formula L)
  | eq (t : Term L) (c : L.𝕂)
  | note (hint : String) (φ : Formula L)

namespace Formula
variable {L : Names}

/-! Abbreviations (l.546–558). -/
def bot : Formula L := neg top
def or (φ ψ : Formula L) : Formula L := neg (and (neg φ) (neg ψ))
/-- DEPARTURE (F5): `φ → ψ ≔ ¬(φ ∧ ¬ψ)`, the parser's; the paper's `¬φ ∨ ψ` means the same. -/
def imp (φ ψ : Formula L) : Formula L := neg (and φ (neg ψ))
def iff (φ ψ : Formula L) : Formula L := and (imp φ ψ) (imp ψ φ)
def all (x : L.𝕍) (φ : Formula L) : Formula L := neg (ex x (neg φ))
def once (I : Interval) (φ : Formula L) : Formula L := since I top φ
def eventually (I : Interval) (φ : Formula L) : Formula L := «until» I top φ
def always (I : Interval) (φ : Formula L) : Formula L := neg (eventually I (neg φ))
/-- `□ φ`, with `[0, ∞)`. -/
def Always (φ : Formula L) : Formula L := always ⟨0, none⟩ φ

/-- The formulas of the paper's grammar (l.541): `U` only as `◇`, `=` only on a variable, no notes, non-empty intervals. -/
def IsMFOTL : Formula L → Prop
  | top | pred _ _ => True
  | neg φ | ex _ φ | agg _ _ _ _ φ => φ.IsMFOTL
  | and φ ψ | letin _ _ φ ψ => φ.IsMFOTL ∧ ψ.IsMFOTL
  | next I φ | prev I φ => (∀ h ∈ I.hi, I.lo ≤ h) ∧ φ.IsMFOTL
  | since I φ ψ => (∀ h ∈ I.hi, I.lo ≤ h) ∧ φ.IsMFOTL ∧ ψ.IsMFOTL
  | «until» I φ ψ => (∀ h ∈ I.hi, I.lo ≤ h) ∧ φ = top ∧ ψ.IsMFOTL
  | eq t _ => ∃ x, t = .var x
  | note _ _ => False

end Formula

end Draft
