/-
  `compileChecked`: the formula's clauses that `compile` gets are those `replay` rebuilds from
  the solution's derivation (`checked_main`), so `replay_sound` covers them.
-/
import Proof.Compiler.CompileRef

namespace EnfflashVerified
open Efc

theorem checked_main {sg : Efc.Sig} {py : Option String} {tnf : Enf.TNFormula} {prog : EF.Program}
    (h : EF.compileChecked sg py tnf = .ok prog) :
    ∃ tnf' : Enf.TNFormula, EF.compile sg py tnf' = .ok prog ∧ tnf'.letMap = tnf.letMap ∧
      tnf'.letNames = tnf.letNames ∧
      ∃ b allowTable held m f d, tnf.mainReplay = some ((b, allowTable, held), m, f, d) ∧
        Enf.replay { sg, b, allowTable, held } m .cau f d = some (tnf'.clauses.take tnf'.mainCount) ∧
        tnf'.clauses.drop tnf'.mainCount = tnf.clauses.drop tnf.mainCount := by
  simp only [EF.compileChecked] at h
  obtain ⟨tnf', hv, hc⟩ := bind_ok' h
  refine ⟨tnf', hc, ?_⟩
  unfold EF.revalidate at hv
  split at hv
  · rename_i b allowTable held m f d hm
    split at hv
    · rename_i cs hcs
      simp only [pure, Except.pure, Except.ok.injEq] at hv
      subst hv
      refine ⟨rfl, rfl, b, allowTable, held, m, f, d, hm, ?_, ?_⟩
      · simp [hcs]
      · simp
    · simp [throw, throwThe, MonadExceptOf.throw] at hv
  · simp [throw, throwThe, MonadExceptOf.throw] at hv

end EnfflashVerified
