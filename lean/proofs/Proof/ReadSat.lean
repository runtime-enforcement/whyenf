/-
  The rules of the program read back hold across the time-points of Algorithm 1
  (`readback_rule_sat`), for a program that passes the check.
-/
import Proof.RunKeeps
import Proof.RuleSat

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Trace
open EnfflashVerified.EfNew (Trace runA proLoop proRange iter)

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hA hp hk

/-- **On Algorithm 1 with the program read back, every rule holds across time-points.** -/
theorem readback_rule_sat (hr : Efc.Check.ruleOk l = true) (Cau Sup : Set U32)
    {ρ : Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ))
    (j : ℕ) :
    ∀ r ∈ (readback S l prog kinds ws tpv).prog.items,
      (∃ sec ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), r ∈ sec.2) →
        RuleSat (readback S l prog kinds ws tpv) Cau Sup hρ hall j r := by
  intro r h1 h2
  have hK := (readback_enf_keeps S table hok hA hp hk hr Cau Sup hρ hall j).1 r h1 h2
  have hD := readback_enf_dholds S table hok hA hp hk hr Cau Sup hρ hall j r h1 h2
  exact rule_sat (readback S l prog kinds ws tpv) Cau Sup hρ hall j r hK hD
    (nextPos_back S hp (rulePasses hr) h1)

end EnfflashVerified
