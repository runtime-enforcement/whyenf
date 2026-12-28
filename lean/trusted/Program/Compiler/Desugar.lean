/-
  **From the parser's formula to the formula of the theorem**: `desugar` writes each operator with the definitions of the
  theorem (`or`, `once`, …), and a `note` tells how it was written; `seconds` gives the units of time their lengths.
  `sigEvents` gives the events of the signature as the theorem has them. (The way back, which the compiler checks, is
  `resugar` in `../../../compiler/Efc/Pol.lean`.)
-/
import trusted.Program.Compiler.Syntax
import trusted.Program.Compiler.Python
import trusted.Spec.Policy

namespace Efc.Pol
open EnfflashVerified (MFOTL EventDecl)

/-- The theorem's terms, intervals and signatures (`Efc` has its own of these names). -/
abbrev PConst := EnfflashVerified.Const
abbrev PTerm := EnfflashVerified.Term
abbrev PInterval := EnfflashVerified.Interval

/-! ## Names and values -/

def i64Min : Int := -9223372036854775808
def i64Max : Int := 9223372036854775807

/-- A constant of a policy as a value of the tool: the compiler refuses integers beyond 64 bits. -/
def val : Dom → Except String PConst
  | .int i => if i64Min ≤ i ∧ i ≤ i64Max then .ok (.Int (Int64.ofInt i)) else
      .error s!"the integer {i} is beyond 64 bits"
  | .str s => .ok (.Str s)
  | .float f => .ok (.Float f.toBits)

mutual
def term : Efc.Term String → Except String PTerm
  | .var x => .ok (.var x)
  | .const d => do .ok (.const (← val d))
  | .app f ts => do .ok (.app f (← terms ts))
def terms : List (Efc.Term String) → Except String (List PTerm)
  | [] => .ok []
  | t :: ts => do .ok ((← term t) :: (← terms ts))
end

/-! ## Intervals: in seconds, as `../trusted/Spec/Policy.lean` counts them (`days`, `months`, …) -/

def seconds : Efc.Span → Option Nat
  | .second u => if 0 ≤ u then some u.toNat else none
  | .minute u o => if 0 ≤ u * 60 + o then some (u * 60 + o).toNat else none
  | .hour u o => if 0 ≤ u * 3600 + o then some (u * 3600 + o).toNat else none
  | .day u o => if 0 < u * 86400 - 3600 + o then some (u * 86400 - 3600 + o).toNat else none
  | .month u o => if 0 < u * 86400 * 28 - 3600 + o then some (u * 86400 * 28 - 3600 + o).toNat else none
  | .year u o => if 0 < u * 86400 * 365 - 3600 + o then some (u * 86400 * 365 - 3600 + o).toNat else none

def ival : Efc.Interval → Except String PInterval
  | .B a b => match seconds a, seconds b with
    | some a, some b => if a ≤ b then .ok ⟨a, some b⟩ else .error "an empty interval"
    | _, _ => .error "a bound of an interval has no length in seconds"
  | .U a => match seconds a with
    | some a => .ok ⟨a, none⟩
    | none => .error "a bound of an interval has no length in seconds"

/-! ## Notes: a list of words, each after its length -/

def words (ws : List String) : String := String.join (ws.map fun w => toString w.length ++ ":" ++ w)

def spanWords : Efc.Span → List String
  | .second u => ["s", toString u]
  | .minute u o => ["m", toString u, toString o]
  | .hour u o => ["h", toString u, toString o]
  | .day u o => ["d", toString u, toString o]
  | .month u o => ["M", toString u, toString o]
  | .year u o => ["y", toString u, toString o]

def intervalWords : Efc.Interval → List String
  | .B a b => "B" :: spanWords a ++ spanWords b
  | .U a => "U" :: spanWords a

def sideWord : Efc.Side → String | .N => "N" | .L => "L" | .R => "R" | .LR => "LR"

def supWord : Efc.Sup → String
  | .Abs => "Abs" | .Itl => "Itl" | .TSup => "TSup" | .Sup => "Sup" | .Obs => "Obs" | .NonObs => "NonObs"

def cauWord : Efc.Cau → String | .Itl => "Itl" | .TCau => "TCau" | .Cau => "Cau" | .NonCau => "NonCau"

def tyWord : Option Efc.Ty → String
  | none => "-" | some .int => "int" | some .str => "string" | some .float => "float"

def aggWord : Efc.AggOp → String
  | .sum => "sum" | .avg => "avg" | .med => "med" | .cnt => "cnt" | .min => "min" | .max => "max" | .std => "std"
  | .assign => "assign"

/-- The name of a built-in aggregation for the functions of the tool (`assign` is the minimum of one value). -/
def aggName : Efc.AggOp → String
  | .sum => "SUM" | .avg => "AVG" | .med => "MED" | .cnt => "CNT" | .min => "MIN"
  | .max => "MAX" | .std => "STD" | .assign => "MIN"

/-! ## From the parser's formulas -/

/-- `φ₁ ∧ … ∧ φₙ` and `φ₁ ∨ … ∨ φₙ` as the theorem's `formula` reads them: `⊤` and `⊥` for none, `φ₁` for one. -/
def conj : List MFOTL → MFOTL
  | [] => .top
  | [φ] => φ
  | φ :: φs => .and φ (conj φs)

def disj : List MFOTL → MFOTL
  | [] => Draft.Formula.bot
  | [φ] => φ
  | φ :: φs => Draft.Formula.or φ (disj φs)

mutual
/-- **The formula `f` in the words of the theorem**, each part with a note of how it was written. -/
def desugar : Efc.F String Unit → Except String MFOTL
  | .mk f _ => form f

def form : Efc.Form String Unit → Except String MFOTL
  | .TT => .ok (.note (words ["TT"]) .top)
  | .FF => .ok (.note (words ["FF"]) Draft.Formula.bot)
  | .eqConst t d => do .ok (.note (words ["eq"]) (.eq (← term t) (← val d)))
  | .pred e ts => do .ok (.note (words ["pred"]) (.pred e (← terms ts)))
  | .flet e (s, c) ps φ ψ => do
    .ok (.note (words (["let", supWord s, cauWord c] ++ ps.map (tyWord ·.2)))
      (.letin e (ps.map (·.1)) (← desugar φ) (← desugar ψ)))
  | .agg y op t gs φ => do
    .ok (.note (words ["agg", aggWord op]) (.agg [y] (aggName op) [← term t] gs (← desugar φ)))
  | .top ys op ts gs φ => do .ok (.note (words ["table"]) (.agg ys op (← terms ts) gs (← desugar φ)))
  | .neg φ => do .ok (.note (words ["neg"]) (.neg (← desugar φ)))
  | .and s φs => do .ok (.note (words ["and", sideWord s, toString φs.length]) (conj (← desugars φs)))
  | .or s φs => do .ok (.note (words ["or", sideWord s, toString φs.length]) (disj (← desugars φs)))
  | .imp s φ ψ => do .ok (.note (words ["imp", sideWord s]) (Draft.Formula.imp (← desugar φ) (← desugar ψ)))
  | .exists x φ => do .ok (.note (words ["ex"]) (.ex x (← desugar φ)))
  | .forall x φ => do .ok (.note (words ["all"]) (Draft.Formula.all x (← desugar φ)))
  | .prev i φ => do .ok (.note (words ("prev" :: intervalWords i)) (.prev (← ival i) (← desugar φ)))
  | .next i φ => do .ok (.note (words ("next" :: intervalWords i)) (.next (← ival i) (← desugar φ)))
  | .once i φ => do .ok (.note (words ("once" :: intervalWords i)) (Draft.Formula.once (← ival i) (← desugar φ)))
  | .eventually i φ => do .ok (.note (words ("eventually" :: intervalWords i)) (Draft.Formula.eventually (← ival i) (← desugar φ)))
  | .historically i φ => do
    .ok (.note (words ("historically" :: intervalWords i)) (MFOTL.historically (← ival i) (← desugar φ)))
  | .always i φ => do .ok (.note (words ("always" :: intervalWords i)) (Draft.Formula.always (← ival i) (← desugar φ)))
  | .since s i φ ψ => do
    .ok (.note (words (["since", sideWord s] ++ intervalWords i)) (.since (← ival i) (← desugar φ) (← desugar ψ)))
  | .until s i φ ψ => do
    .ok (.note (words (["until", sideWord s] ++ intervalWords i)) (.«until» (← ival i) (← desugar φ) (← desugar ψ)))
  | .type φ (s, c) => do .ok (.note (words ["type", supWord s, cauWord c]) (← desugar φ))
  | .label l φ => do .ok (.note (words ["label", l]) (← desugar φ))
  | .pred' .. | .flet' .. => .error "a formula of the compiler, not of the parser"

def desugars : List (Efc.F String Unit) → Except String (List MFOTL)
  | [] => .ok []
  | φ :: φs => do .ok ((← desugar φ) :: (← desugars φs))
end

/-! ## The signature -/

/-- The events that the signature declares, as the theorem has them, in the order of `EF.eventDecls`. -/
def sigEvents (sg : Efc.Sig) : List EventDecl :=
  let es := (EF.sigEntries sg).filterMap fun (k, e) => match e with
    | .pred p => if p.kind == .Trace && k != "~tp" && k != "tick" then
        some ({ event := k, arity := p.arity, causable := p.enftype.isCausable,
                suppressable := p.enftype.isSuppressable } : EventDecl) else none
    | _ => none
  es.mergeSort fun a b => decide (a.event ≤ b.event)

end Efc.Pol
