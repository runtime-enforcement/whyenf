/-
  **Glue for `Enforces.lean`**, trusted to match the Rust code: the compiler as a function, what the
  engine is given by its host, and the engine's initial state for a loaded program, as
  `enfflash/src/lean_ffi.rs` makes it (`Lift.lean` copies the program into the engine's types).
-/
import Spec.Driver
import Efc.Export

namespace EnfflashVerified.Named
open Aeneas Aeneas.Std enfflash_core EnfflashCore

/-- The compiler: the program of the policy `f`, for any result `t` of its extraction. -/
def compile (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula) (py : Option String) (t : Efc.Enf.TNFormula) :
    Except String Efc.Core.Loaded := do
  let (f0, _) ← Efc.verifiedFront fixSince sg f
  let o ← Efc.verifiedBuild fixSince sg f f0 py t
  pure o.l

abbrev Row := alloc.vec.Vec V

/-- What the engine calls: comparison and hashing of values and rows (any), the user's functions. -/
structure Host where
  F : Type
  funs : F
  key : coll.Key V
  rowKey : coll.Key Row
  calls : coll.Functions F V

/-- Rows are vectors of values. -/
def Host.row (H : Host) : coll.Tuple Row V := ⟨H.rowKey, fun v => .ok v.deref, .ok⟩

variable (H : Host) (l : Efc.Core.Loaded)

/-- The new table of a relation (`relation` in `lean_ffi.rs`; unused if it has no rows). -/
def newTable : Efc.Core.Rel → Result (table.Table V Row)
  | .rows w sparse => do
    let w ← Result.ofOption (usize w) .integerOverflow
    if sparse then table.Table.sparse H.key H.row w core.num.Usize.MAX else table.Table.new H.key H.row w
  | _ => table.Table.new H.key H.row 0#usize

/-- The engine's program and its initial state. -/
def create : Result (engine.Program V × engine.Engine V Row) := do
  let tables ← l.rels.mapM (newTable H)
  let none' ← newTable H (.check 0)
  let prog ← Result.ofOption (liftProgram l.prog) .integerOverflow
  let rels ← Result.ofOption (liftRels (fun p => tables.getD p none') l.rels >>= vec) .integerOverflow
  let windows ← Result.ofOption (l.windows.mapM liftWindow >>= vec) .integerOverflow
  let e ← engine.Engine.new H.key H.row prog rels windows
  .ok (prog, e)

end EnfflashVerified.Named
