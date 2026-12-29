/- **`replay` with more held LETs gives the same clauses** (D4, for `rebuildLet`): it only looks whether the held LET of a deferred effect is there. -/
import Proof.New.Typing.PlainLet
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf
namespace Mono

def Le {α : Type} (a b : Option α) : Prop := ∀ x, a = some x → b = some x
theorem le_refl {α : Type} (a : Option α) : Le a a := fun _ h => h
theorem le_none {α : Type} (b : Option α) : Le none b := fun _ h => nomatch h
theorem le_map {α β : Type} {a b : Option α} (f : α → β) (h : Le a b) : Le (a.map f) (b.map f) := fun x hx => by
  obtain ⟨y, h1, h2⟩ := Option.map_eq_some_iff.1 hx; rw [h y h1]; exact congrArg some h2
theorem le_bind {α β : Type} {a b : Option α} (f : α → Option β) (h : Le a b) : Le (a.bind f) (b.bind f) := fun x hx => by
  obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 hx; rw [h y h1]; exact h2
theorem le_mapM {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, Le (f a) (g a)) → Le (l.mapM f) (l.mapM g)
  | [], _ => by simp only [List.mapM_nil]; exact le_refl _
  | a :: l, h => fun x hx => by
    rw [List.mapM_cons] at hx ⊢
    obtain ⟨b, h1, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨bs, h2, hx⟩ := Option.bind_eq_some_iff.1 hx
    rw [h a (.head _) b h1]
    show (List.mapM g l).bind _ = _
    rw [le_mapM (fun a ha => h a (.tail _ ha)) bs h2]; exact hx
theorem le_two {α : Type} {a b a' b' : Option (List α)} (h : Le a a') (h' : Le b b') :
    Le (match (generalizing := false) a, b with | some x, some y => some (x ++ y) | _, _ => none) (match (generalizing := false) a', b' with | some x, some y => some (x ++ y) | _, _ => none) := fun x hx => by
  cases a <;> cases b <;> try (cases hx; done)
  have h1 := h _ rfl; have h2 := h' _ rfl
  clear h h'
  subst h1 h2; exact hx
theorem le_guard {α : Type} {b b' : Bool} {x y : Option α} (hb : b = true → b' = true) (h : Le x y) :
    Le (if (!b) = true then none else x) (if (!b') = true then none else y) := by
  cases b
  · exact le_none _
  · rw [hb rfl]; exact h

theorem held_mono {ctx : Ctx} {m : LetMap} {H H' : List LetD} (hs : H ⊆ H') {i f h} (e : heldOk ctx m H i f h = true) :
    heldOk { ctx with held := H' } m H' i f h = true := by
  unfold heldOk at e ⊢
  cases h with
  | none => rfl
  | some h =>
    have hsp : heldSpec { ctx with held := H' } m i f = heldSpec ctx m i f := rfl
    dsimp only at e ⊢
    rw [hsp]
    split at e
    · rename_i hs' h1
      simp only [Bool.and_eq_true] at e ⊢
      refine ⟨e.1, ?_⟩
      obtain ⟨ld, h2, h3⟩ := List.any_eq_true.1 e.2
      exact List.any_eq_true.2 ⟨ld, hs h2, h3⟩
    · cases e

theorem mono {ctx : Ctx} {m : LetMap} {H : List LetD} (hs : ctx.held ⊆ H) : ∀ (k : Nat) (d : Deriv) (t : Enftype) (f : TF), sizeOf d ≤ k →
    Le (replay ctx m t f d) (replay { ctx with held := H } m t f d) := by
  intro k
  induction k with
  | zero => intro d t f h; cases d <;> simp at h
  | succ k ih =>
    intro d t f hk
    have hq : ∀ p x, quantCls { ctx with held := H } m p x = quantCls ctx m p x := fun _ _ => rfl
    unfold replay
    dsimp only
    refine le_map _ ?_
    split
    all_goals try simp only [Deriv.one.sizeOf_spec, Deriv.all.sizeOf_spec, Deriv.pick.sizeOf_spec, Deriv.ev.sizeOf_spec] at hk
    all_goals repeat' first
      | exact le_refl _
      | exact le_none _
      | refine le_map _ ?_
      | refine le_bind _ ?_
      | refine le_guard (held_mono hs) ?_
      | exact ih _ _ _ (by omega)
      | refine le_two (ih _ _ _ ?_) (ih _ _ _ ?_)
      | split
    all_goals first
      | (refine le_mapM fun a ha => ih _ _ _ ?_
         have : sizeOf a.1.2 < _ := List.sizeOf_lt_of_mem (List.of_mem_zip a.2).2
         change sizeOf a.1.2 ≤ k
         omega)
      | (simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hk; omega)
      | (simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hk
         rename_i e1 e2 _ _ _ _ e3 e4
         have r1 := ih _ _ _ (by omega) _ e1
         have r2 := ih _ _ _ (by omega) _ e2
         rw [r1] at e3; rw [r2] at e4
         cases e3; cases e4; exact le_refl _)
      | (simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hk
         rename_i e1 e2 _ _ h0
         exact (h0 _ _ (ih _ _ _ (by omega) _ e1) (ih _ _ _ (by omega) _ e2)).elim)
      | trace_state
end Mono
