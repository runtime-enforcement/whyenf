/-
  **What the names can be used for** (`Caps`), for the types of the compiler's formulas (`TyD`).
-/
import Proof.New.Typing.KeepN
import Proof.New.Typing.AllExact
open Efc Efc.Enf
namespace GuardKeep

/-- What the names are. `G`: lets whose rows the tool has, and events. `C`, `S`: may be caused, suppressed (events and lets). `E`: events, no lets. -/
structure Caps where
  (G C S E : String → Prop)
end GuardKeep
