/-
  `loop` is monotone in its body, so that Lean accepts the recursive functions that
  contain loops.
-/
import Aeneas

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open Lean.Order

theorem loop_mono_body {α : Type u} {β : Type v} {b c : α → Result (ControlFlow α β)}
    (h : ∀ x, b x ⊑ c x) : (loop b) ⊑ (loop c) := by
  -- what `loop` does after its body
  let k (l : α → Result β) (r : ControlFlow α β) : Result β := match r with
    | .cont x => l x
    | .done y => ok y
  have hk : monotone k := by
    intro l l' hl r
    cases r with
    | cont x => exact hl x
    | done y => exact PartialOrder.rel_refl
  refine loop.fixpoint_induct b (fun l => l ⊑ loop c) ?_ ?_
  · intro chain hchain hall
    exact csup_le hchain hall
  · intro l hl x
    rw [loop.eq_1 c x]
    have h₁ : Std.bind (b x) (k l) ⊑ Std.bind (c x) (k l) :=
      bind_mono (fun m => m) (fun _ => k l) (fun _ _ hm => hm)
        (fun _ _ _ => PartialOrder.rel_refl) _ _ (h x)
    have h₂ : Std.bind (c x) (k l) ⊑ Std.bind (c x) (k (loop c)) :=
      bind_mono (fun _ => c x) k (fun _ _ _ => PartialOrder.rel_refl) hk _ _ hl
    exact PartialOrder.rel_trans h₁ h₂

@[partial_fixpoint_monotone]
theorem monotone_loop {γ : Sort w} [PartialOrder γ] {α : Type u} {β : Type v}
    (body : γ → α → Result (ControlFlow α β)) (x : α)
    (h : monotone body) : monotone fun f => loop (body f) x := by
  intro f g hfg
  exact loop_mono_body (fun y => h f g hfg y) x

end EnfflashCore
