/-
  The structure of the program (`σP`) from the engine's (`σC`): the arguments of each event put
  back in program order (`unord`); `Reord` then holds by construction (`unord_reord`).
-/
import Proof.Compiler.Ext
namespace EnfflashVerified
open Paper Efc LoadProof

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V}

/-- `σC` with the arguments of each event put back in program order: `σC` has the arguments of
    the relation `e` in the order `oE e`. -/
def unord (oE : S.voc.ℰ → Option (List Nat)) (σC : Str S.voc.toSignature) : Str S.voc.toSignature :=
  ⟨σC.τ, fun i => {ev | ∃ ev' ∈ σC.D i, ev'.e = ev.e ∧ ev'.args = ordFn (oE ev.e) ev.args}⟩

theorem unord_reord {ord : AMap (List Nat)} {oE : S.voc.ℰ → Option (List Nat)}
    (hrel : ∀ n, oE (M.rel n) = ord.find n) (hcmp : ∀ op, oE (M.cmp op) = none)
    (σC : Str S.voc.toSignature) : Reord M ord (unord oE σC) σC where
  ev i n ds _ := by
    constructor
    · rintro ⟨ev, ⟨ev', hev', he, ha⟩, hen, rfl⟩
      exact ⟨ev', hev', he.trans hen, by rw [ha, hen, hrel]⟩
    · rintro ⟨ev', hev', he, ha⟩
      have hlen : ds.length = S.voc.ι (M.rel n) := by
        rw [← he, ← ev'.arity, ha]
        cases ord.find n <;> simp [ordFn]
      exact ⟨⟨M.rel n, ds, hlen⟩, ⟨ev', hev', he, by rw [ha, hrel]⟩, rfl, rfl⟩
  cmp i op ds := by
    constructor
    · rintro ⟨ev, ⟨ev', hev', he, ha⟩, hen, rfl⟩
      exact ⟨ev', hev', he.trans hen, by rw [ha, hen, hcmp]; rfl⟩
    · rintro ⟨ev', hev', he, rfl⟩
      exact ⟨ev', ⟨ev', hev', rfl, by rw [he, hcmp]; rfl⟩, he, rfl⟩

end EnfflashVerified
