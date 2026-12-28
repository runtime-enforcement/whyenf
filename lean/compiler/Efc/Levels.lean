/-! Levels of positions (relation, column), so that no cycle of flows makes new values: `Check` tests it on the program,
`Extract` on the clauses of a solution. -/

namespace Efc
namespace Check

/-- A flow of values from `src` to `dst`. -/
structure Flow where
  src : Nat × Nat
  dst : Nat × Nat
  fresh : Bool

def levelOf (lv : List ((Nat × Nat) × Nat)) (q : Nat × Nat) : Nat :=
  ((lv.find? (·.1 == q)).map (·.2)).getD 0

/-- Levels by relaxation: as many rounds as flows, plus one. -/
def levels (fs : List Flow) : List ((Nat × Nat) × Nat) :=
  (List.range (fs.length + 1)).foldl (fun lv _ => fs.foldl (fun lv f =>
    let n := levelOf lv f.src + (if f.fresh then 1 else 0)
    if levelOf lv f.dst < n then (f.dst, n) :: lv else lv) lv) []

/-- The levels `lv` do not decrease along a flow, and increase along a fresh one. -/
def levelsOk (fs : List Flow) (lv : List ((Nat × Nat) × Nat)) : Bool :=
  fs.all fun f => levelOf lv f.src + (if f.fresh then 1 else 0) ≤ levelOf lv f.dst

end Check
end Efc
