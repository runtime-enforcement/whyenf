/-
  **The notes of the engine** (`--label`): adding one changes nothing else (`Noted`), and nothing in the state of the
  engine speaks of them (`Run.noted`).
-/
import EnfflashCore.EngineHappen

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine

variable {R V : Type}

/-- `e'` is `e`, but for its notes. -/
def Noted (e e' : engine.Engine V R) : Prop := ∃ n, e' = { e with notes := n }

theorem note_spec (K : coll.Key V) (I : coll.Tuple R V) (e : engine.Engine V R) (n : engine.Note V R) :
    Ret (engine.Engine.note K I e n) (Noted e) := by
  unfold engine.Engine.note
  cases e.notes with
  | none => exact ret_ok.2 ⟨e.notes, rfl⟩
  | some ns => exact (ret_push ns n).bind fun ns' _ => ret_ok.2 ⟨_, rfl⟩

/-- A step that adds a note if the engine keeps them. -/
theorem noting_spec (K : coll.Key V) (I : coll.Tuple R V) (e : engine.Engine V R) {m : Result (engine.Engine V R)}
    (h : Ret m (Noted e)) {β : Type} {k : engine.Engine V R → Result β} {q : β → Prop} (hk : ∀ n, Ret (k { e with notes := n }) q) :
    Ret (do
      let b ← engine.Engine.noting K I e
      let e' ← if b then m else ok e
      k e') q := by
  refine Ret.bind (p := fun _ => True) ?_ fun b _ => ?_
  · unfold engine.Engine.noting; cases e.notes <;> exact ret_ok.2 trivial
  · refine Ret.bind (p := Noted e) (rgo_if (fun _ => h) fun _ => ret_ok.2 ⟨e.notes, rfl⟩) ?_
    rintro _ ⟨n, rfl⟩; exact hk n

theorem excuse_of_ret (w : engine.When) : Ret (engine.excuse_of w) fun _ => True := by
  unfold engine.excuse_of; cases w <;> exact ret_ok.2 trivial

theorem Run.noted {G : Setup R V} {τ : ℕ} {T : U32 → Set (ℕ × List V)} {D : Set (U32 × List V)}
    {e : engine.Engine V R} {C N : Set (U32 × List V)} (h : Run G τ T D e C N) (n : Option (alloc.vec.Vec (engine.Note V R))) :
    Run G τ T D { e with notes := n } C N :=
  ⟨h.mid, h.caused, h.suppressed, h.events, h.lens, h.listed, h.inRange⟩

end EnfflashCore
