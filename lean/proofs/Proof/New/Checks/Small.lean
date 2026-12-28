import Proof.Named.EfCalls
import Efc.Sizes

/-! **Checks 27 and 30 of `Fragment.checks`**: every number of a function in the program is in the table of functions; names keep
their characters (`EF.san`), so no other name of the formula becomes an event's. -/

namespace EnfflashVerified.Checks
open Efc

theorem callNumsOk_load {pg : Efc.EF.Program} {l : Efc.Core.Loaded} (h : Efc.Load.load pg = .ok l) : Efc.RunCheck.callNumsOk l = true :=
  (LoadNums.nums_load h).1

theorem sanApart_true (sg : Efc.Sig) (f0 : TyFormula) : Sizes.sanApart sg f0 = true := by
  simp [Sizes.sanApart, EF.san]

end EnfflashVerified.Checks
