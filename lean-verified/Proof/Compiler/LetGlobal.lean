/-
  **Every let of the user's formula means its body on the run** (`lets_mean`): the per-let
  assembly (`now_let_compiled`, `once_let_compiled`, `since_let_compiled`) instantiated from
  the compiler's exported facts (`compileFront_spec`, `checked_main`) and the run's
  placement facts (`c2_global`).
-/
import Proof.Compiler.LetAssembly
import Proof.Compiler.HeldProv

namespace EnfflashVerified
open Efc

/-- `rebuildTable` keeps the let's name and parameters. -/
theorem rebuildTable_name {sg : Efc.Sig} {reps : List Enf.NowReplay} {obl : Bool} {tl tl' : Enf.TLet}
    (h : EF.rebuildTable sg reps obl tl = .ok tl') : tl'.name = tl.name ∧ tl'.args = tl.args := by
  cases hs0 : tl.switchPos with
  | none => rw [rebuildTable_other h (by simp [hs0]) (by simp [hs0])]; exact ⟨rfl, rfl⟩
  | some sw =>
    cases sw with
    | once i0 t0 =>
      rcases rebuildTable_once h hs0 with hx | ⟨-, -, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hx⟩ := hx
        rw [hx.2.2.2.2.2]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    | since i0 l0 r0 =>
      rcases rebuildTable_since h hs0 with hx | ⟨-, -, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩ := hx
        rw [hx.2.2.2.2.2.2.2]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    | _ => rw [rebuildTable_other h (by simp [hs0]) (by simp [hs0])]; exact ⟨rfl, rfl⟩

/-- What `droppedPlain` checks: a filter let of the items is kept. -/
theorem droppedPlain_spec {sg : Efc.Sig} {tnf : Enf.TNFormula} {pg : EF.Program}
    (h : EF.droppedPlain sg tnf pg = true) {items : List EF.Item} {pc : List (List EF.RuleDef)}
    {known : List String} (hst : EF.compileStages sg tnf = .ok (items, pc, known))
    {d : EF.LetDef} (hd : EF.Item.let_ d ∈ items) (hf : d.isFilter = true) :
    d.name ∈ pg.items.map EF.Item.defName := by
  unfold EF.droppedPlain at h
  rw [hst] at h
  have := List.all_eq_true.1 h _ hd
  simp only [hf, Bool.not_true, Bool.false_or, List.contains_iff_mem] at this
  simpa using this

/-- A name that no held let has is neither excused nor marked by the effects. -/
theorem not_excused {tnf : Enf.TNFormula} (hhok : EF.heldNamesOk tnf = true)
    {b : Efc.Span} {at' : Bool} {held : List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some ((b, at', held), m, f, d)) {x : String} (hx : ∀ ld ∈ held, ld.name ≠ x) :
    (stagesExcuses tnf).contains x = false ∧ (stagesMarked tnf).contains x = false := by
  obtain ⟨-, hspec⟩ := heldNamesOk_spec hhok hmr
  have key : ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ hh, EF.Effect.held e = some hh → hh.name ≠ x := by
    intro cl hcl e he hh hhe hn
    obtain ⟨⟨ld, hld, hln⟩, -⟩ := hspec cl hcl e he hh hhe
    exact hx ld hld (hln.trans hn)
  constructor
  · apply Bool.eq_false_iff.2; intro hc
    have hm : x ∈ stagesExcuses tnf := by simpa using hc
    unfold stagesExcuses at hm
    simp only [List.mem_flatMap, List.mem_map, List.mem_filterMap] at hm
    obtain ⟨cl, hcl, hh, ⟨e, he, hhe⟩, rfl⟩ := hm
    exact key cl hcl e he hh hhe rfl
  · apply Bool.eq_false_iff.2; intro hc
    have hm : x ∈ stagesMarked tnf := by simpa using hc
    unfold stagesMarked at hm
    simp only [List.mem_flatMap, List.mem_filterMap] at hm
    obtain ⟨cl, hcl, hh, ⟨e, he, hhe⟩, hif⟩ := hm
    split at hif
    · cases hif; exact key cl hcl e he hh hhe rfl
    · cases hif

end EnfflashVerified
