import trusted.Program.Compiler.Desugar
import Efc.Names

/-! # The names of the lets of a policy -/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-- The events that every log has. -/
def builtins : List String := ["tp", "ts", "tick"]

/-- The lets of the policy. -/
def lets : MFOTL → List String
  | .top | .pred .. | .eq .. => []
  | .letin e _ φ ψ => e :: (lets φ ++ lets ψ)
  | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ | .note _ φ => lets φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => lets φ ++ lets ψ

/-- The events and lets that the policy names. -/
def names : MFOTL → List String
  | .top | .eq .. => []
  | .pred e _ => [e]
  | .letin e _ φ ψ => e :: (names φ ++ names ψ)
  | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ | .note _ φ => names φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => names φ ++ names ψ

/-- The policy with the names of its events and lets mapped by `g`. -/
def mapNames (g : String → String) : MFOTL → MFOTL
  | .pred e ts => .pred (g e) ts
  | .letin e xs φ ψ => .letin (g e) xs (mapNames g φ) (mapNames g ψ)
  | .top => .top
  | .eq t c => .eq t c
  | .neg φ => .neg (mapNames g φ)
  | .ex x φ => .ex x (mapNames g φ)
  | .prev i φ => .prev i (mapNames g φ)
  | .next i φ => .next i (mapNames g φ)
  | .agg ys op ts gs φ => .agg ys op ts gs (mapNames g φ)
  | .note s φ => .note s (mapNames g φ)
  | .and φ ψ => .and (mapNames g φ) (mapNames g ψ)
  | .since i φ ψ => .since i (mapNames g φ) (mapNames g ψ)
  | .«until» i φ ψ => .«until» i (mapNames g φ) (mapNames g ψ)

/-- A name that the tool can tell from all others. -/
def okName (n : String) : Bool := n != "" && decide (n.utf8ByteSize < 4294967296)

/-- The new names with the numbers from `n` on. -/
def newNames (n k : Nat) : List String := (List.range k).map fun j => "Let" ++ toString (n + j)

/-- The policy with the names `ns` for the lets `ls`; `evs`: the names of events. -/
def apart (evs ls ns : List String) (φ : MFOTL) : Option MFOTL :=
  if ls.length ≤ ns.length ∧ ns.Nodup ∧ ls.all (fun q => okName q && !evs.contains q) ∧
      ns.all (fun q => okName q && !evs.contains q && !(names φ).contains q) then
    some (mapNames (fun e => if ls.contains e then ns.getD (ls.idxOf e) e else e) φ)
  else none

/-- The compiler writes a let `r` also as `r_pos` and `r_neg`. Is one of them in `used` (sanitized)? -/
def clash (used : List String) (r : String) : Bool :=
  used.contains (EF.san r ++ "_pos") || used.contains (EF.san r ++ "_neg")

/-- **The policy with new names for some lets**: for those called `Cau_…` or `Sup_…`, the names of obligations, and for a let
    `r` if `r_pos` or `r_neg` is the name of an event or a let. -/
def renameLets (evs : List String) (φ : MFOTL) : Option MFOTL :=
  let used := (evs ++ names φ).map EF.san
  match ((lets φ).filter fun r => EF.reservedName r || clash used r).eraseDups with
  | [] => some φ
  | bad => apart evs bad (newNames (EF.startAt (evs ++ names φ)) bad.length) φ
end Efc.Pol
