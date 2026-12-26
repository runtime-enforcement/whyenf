/-
  The engine runs the EF program that its program reads back as (`EngineRunsItsProgram`).
-/
import Proof.ReadRules
import Spec.Engine

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

theorem sameKinds_refl {R : Type} (k : List (eval.Relation V R)) : SameKinds k k := by
  refine ⟨rfl, fun i r r' h h' => ?_⟩
  rw [h] at h'; cases h'
  cases r <;> simp

theorem engine_runs_its_program : EngineRunsItsProgram V := by
  intro R F K I J S cells funs hR hf l hok hA prog hp table kinds hk ws hw tpv rels hrels windows hwin hnew steps hsteps
  have hG := good S cells table hok hA hp hk ws
  have hX := programIs (tpv := tpv) S cells table (ws := ws) hok hA hp hk
  have hW : WindowsAre (setupOf S cells l prog kinds ws) windows.val := by
    rw [hwin]; exact windowsAre S cells hok hp hw
  refine engine_correct K I J hR hf hG hX hW rels (by rw [hrels]; exact sameKinds_refl kinds) ?_ steps hsteps
  intro p t hpt
  rw [hrels] at hpt
  rcases liftRels_get hk p.val with ⟨_, h2⟩ | ⟨r, k, h1, h2, h3⟩
  · rw [h2] at hpt; cases hpt
  · rw [h2] at hpt; cases hpt
    cases r with
    | rows w sp =>
      simp only [liftRel, Option.some.injEq] at h3
      cases h3
      exact hnew p.val (List.getElem?_eq_some_iff.1 h1).1
    | test => simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
              obtain ⟨_, _, _, _, he⟩ := h3; cases he
    | check => simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3
               obtain ⟨_, _, he⟩ := h3; cases he

end EnfflashVerified
