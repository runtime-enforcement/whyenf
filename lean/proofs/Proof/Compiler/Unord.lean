/-
  The structure of the program (`σP`) from the engine's (`σC`): the arguments of each event put
  back in program order (`unord`); `Reord` then holds by construction (`unord_reord`).
-/
import Proof.Compiler.Ext
namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V}

/-- `σC` with the arguments of each event put back in program order: `σC` has the arguments of
    the relation `e` in the order `oE e`. -/
def unord (oE : S.voc.ℰ → Option (List Nat)) (σC : Draft.Str S.voc) : Draft.Str S.voc :=
  ⟨σC.τ, fun i => {ev | (ev.1, ordFn (oE ev.1) ev.2) ∈ σC.D i}⟩

theorem unord_reord {ord : AMap (List Nat)} {oE : S.voc.ℰ → Option (List Nat)}
    (hrel : ∀ n, oE (M.rel n) = ord.find n) (hcmp : ∀ op, oE (M.cmp op) = none)
    (σC : Draft.Str S.voc) : Reord M ord (unord oE σC) σC where
  ev i n ds _ := by
    show (M.rel n, ordFn (oE (M.rel n)) ds) ∈ σC.D i ↔ _
    rw [hrel]
  cmp i op ds := by
    show (M.cmp op, ordFn (oE (M.cmp op)) ds) ∈ σC.D i ↔ _
    rw [hcmp]; rfl

end EnfflashVerified
