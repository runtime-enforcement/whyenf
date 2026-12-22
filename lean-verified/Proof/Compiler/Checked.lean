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
      (∃ b allowTable held m f d, tnf.mainReplay = some ((b, allowTable, held), m, f, d) ∧
        Enf.replay { sg, b, allowTable, held } m .cau f d = some (tnf'.clauses.take tnf'.mainCount)) ∧
      ∃ lcs, tnf.letChecks.mapM (fun (r, d) => Enf.rebuildLet sg r d) = some lcs ∧
        tnf'.clauses.drop tnf'.mainCount = lcs.flatten.reverse := by
  simp only [EF.compileChecked] at h
  obtain ⟨tnf', hv, hc⟩ := bind_ok' h
  refine ⟨tnf', hc, ?_⟩
  unfold EF.revalidate at hv
  split at hv
  · rename_i b allowTable held m f d hm
    split at hv
    · rename_i cs lcs hcs hlcs
      simp only [pure, Except.pure, Except.ok.injEq] at hv
      subst hv
      refine ⟨rfl, rfl, ⟨b, allowTable, held, m, f, d, hm, by simp [hcs]⟩, lcs, hlcs, by simp⟩
    all_goals simp [throw, throwThe, MonadExceptOf.throw] at hv
  · simp [throw, throwThe, MonadExceptOf.throw] at hv

/-- Each let clause of the checked program is a clause that `rebuildLet` rebuilds. -/
theorem checked_let {sg : Efc.Sig} {checks : List (Enf.LetRecipe × Enf.Deriv)} {lcs : List (List Enf.Clause)}
    (h : checks.mapM (fun (r, d) => Enf.rebuildLet sg r d) = some lcs) {cl : Enf.Clause}
    (hcl : cl ∈ lcs.flatten.reverse) :
    ∃ r d cs, (r, d) ∈ checks ∧ Enf.rebuildLet sg r d = some cs ∧ cl ∈ cs := by
  rw [List.mem_reverse, List.mem_flatten] at hcl
  obtain ⟨cs, hcs, hcl⟩ := hcl
  induction checks generalizing lcs with
  | nil => simp at h; subst h; simp at hcs
  | cons x xs ih =>
    obtain ⟨r, d⟩ := x
    simp only [List.mapM_cons] at h
    cases h0 : Enf.rebuildLet sg r d with
    | none => simp [h0] at h
    | some c0 =>
    cases hrest : List.mapM (fun x => Enf.rebuildLet sg x.1 x.2) xs with
    | none => simp [h0, hrest] at h
    | some rest =>
    simp [h0, hrest] at h; subst h
    rcases List.mem_cons.1 hcs with rfl | hcs
    · exact ⟨r, d, _, .head _, h0, hcl⟩
    · obtain ⟨r', d', cs', hm, hr, hc⟩ := ih hrest hcs
      exact ⟨r', d', cs', .tail _ hm, hr, hc⟩

end EnfflashVerified
