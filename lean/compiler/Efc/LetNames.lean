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

/-- Is `r` with an ending in `used`? The compiler may make this name itself. -/
def clash (used : List String) (r : String) : Bool :=
  used.any fun u => (EF.san r).toList.isPrefixOf u.toList && EF.isEnding (u.toList.drop (EF.san r).toList.length)

/-- Is this the name of a deadline table, `Held0`, `Held1`, …, alone or with an ending? -/
def heldName (r : String) : Bool := EF.isPrefix (EF.san r) "Held" && (EF.madeNum r).isSome

/-- The names of the program's own relations. -/
def ownNames : List String := ["_tp", "~tp"] ++ EF.cmpNames

/-- Does the let `r` need a new name? (`Cau` and `Sup` do: the compiler may make `Cau_dd` of a let `Cau`. A name with `#` does:
    `types` calls the solutions of a let `e` `e#cau0`, `e#sup0`, …; the parser gives no such name.) -/
def rename (used : List String) (r : String) : Bool :=
  ownNames.contains r || EF.reservedName (r ++ "_") || heldName r || clash used r || r.toList.contains '#'

/-- **The policy with new names for some lets**: for those called like a relation of the program itself (`_tp`, `==`), `Cau_…` or
    `Sup_…`, the names of obligations, like a deadline table, or with a `#`, and for a let `r` if `r` with an ending is the name of an event or a let. -/
def renameLets (evs : List String) (φ : MFOTL) : Option MFOTL :=
  let used := (evs ++ names φ).map EF.san
  match ((lets φ).filter (rename used)).eraseDups with
  | [] => some φ
  | bad => apart evs bad (newNames (EF.startAt (evs ++ names φ)) bad.length) φ
end Efc.Pol
