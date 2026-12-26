/-
  **Calls that return** (`Tot`): without the exception for sizes that `Ret` has. Needed for "the tool starts".
-/
import EnfflashCore.EvalBasics

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result ControlFlow EnfflashCore

/-- `m` returns, with a result that satisfies `p`. -/
def Tot {α : Type} (m : Result α) (p : α → Prop) : Prop := ∃ x, m = ok x ∧ p x

theorem tot_ok {α : Type} {x : α} {p : α → Prop} (h : p x) : Tot (ok x) p := ⟨x, rfl, h⟩

theorem Tot.mono {α : Type} {m : Result α} {p q : α → Prop} (h : Tot m p) (hpq : ∀ x, p x → q x) : Tot m q := by
  obtain ⟨x, rfl, hx⟩ := h; exact ⟨x, rfl, hpq x hx⟩

theorem Tot.ret {α : Type} {m : Result α} {p : α → Prop} (h : Tot m p) : Ret m p := by
  obtain ⟨x, rfl, hx⟩ := h; exact ret_ok.2 hx

theorem Tot.sbind {α β : Type} {m : Result α} {k : α → Result β} {p : α → Prop} {q : β → Prop} (h : Tot m p)
    (hk : ∀ x, p x → Tot (k x) q) : Tot (Std.bind m k) q := by
  obtain ⟨x, rfl, hx⟩ := h
  obtain ⟨y, hy, hq⟩ := hk x hx
  exact ⟨y, by rw [← hy]; exact bind_tc_ok x k, hq⟩

theorem Tot.bind {α β : Type} {m : Result α} {k : α → Result β} {p : α → Prop} {q : β → Prop} (h : Tot m p)
    (hk : ∀ x, p x → Tot (k x) q) : Tot (do let x ← m; k x) q := h.sbind hk

theorem tgo {α β : Type} {m : Result α} {x : α} {k : α → Result β} {p : β → Prop} (hm : m = ok x) (h : Tot (k x) p) :
    Tot (do let y ← m; k y) p := Tot.bind (p := fun y => y = x) ⟨x, hm, rfl⟩ fun y hy => hy ▸ h

/-- One step of a call, for equations. -/
theorem ego {α β : Type} {m : Result α} {x : α} {k : α → Result β} {r : Result β} (hm : m = ok x) (h : k x = r) :
    (do let y ← m; k y) = r := by subst hm; exact (bind_tc_ok x k).trans h

theorem ebad {α β : Type} {m : Result α} {e : Error} {k : α → Result β} (hm : m = .fail e) : (do let y ← m; k y) = .fail e := by
  subst hm; exact bind_tc_fail e k

theorem Tot.loop {α β : Type} {body : α → Result (ControlFlow α β)} (inv : α → Prop) (μ : α → ℕ) (post : β → Prop)
    (hb : ∀ x, inv x → Tot (body x) fun r => match r with
      | .done y => post y
      | .cont x' => inv x' ∧ μ x' < μ x)
    {x : α} (hx : inv x) : Tot (Std.loop body x) post := by
  generalize hn : μ x = n
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rw [Std.loop.eq_1]
    refine (hb x hx).sbind ?_
    intro r hr
    cases r with
    | cont x' => exact ih _ hr.2 hr.1 rfl
    | done z => exact tot_ok hr

theorem tot_push {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    Tot (alloc.vec.Vec.push v x) fun v' => v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · exact tot_ok (by simp)
  · rename_i hn; exact absurd (by simp; scalar_tac) hn

unseal Result in
theorem tot_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : Tot m p := by
  refine Aeneas.Data.Coinductive.DWP.induction (θ := WP.effectWP) (P := fun m _ => Tot m p) ?_ ?_ h
  · intro x _ hx; exact ⟨x, rfl, hx⟩
  · intro e k _ hk; cases e; exact hk.elim

theorem tot_succ (i : Usize) (h : i.val < Usize.max) : Tot (i + 1#usize) fun j => j.val = i.val + 1 := by
  exact (tot_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by simpa using h))).mono fun j hj => by simpa using hj

/-- A loop that pushes one element for each of `l`. -/
theorem tot_push_loop {β : Type} {body : alloc.vec.Vec β × Usize → Result (ControlFlow (alloc.vec.Vec β × Usize) (alloc.vec.Vec β))}
    (l : List β)
    (hs : ∀ (s : alloc.vec.Vec β) (i : Usize) (_ : i.val < l.length), s.val = l.take i.val →
      Tot (body (s, i)) fun r => ∃ s' j, r = .cont (s', j) ∧ j.val = i.val + 1 ∧ s'.val = s.val ++ [l[i.val]])
    (he : ∀ (s : alloc.vec.Vec β) (i : Usize), i.val = l.length → Tot (body (s, i)) fun r => r = .done s) :
    Tot (Std.loop body (alloc.vec.Vec.new β, 0#usize)) fun v => v.val = l := by
  refine Tot.loop (fun x => x.2.val ≤ l.length ∧ x.1.val = l.take x.2.val) (fun x => l.length - x.2.val) _ ?_ ⟨by simp, by simp⟩
  rintro ⟨s, i⟩ ⟨hi, hI⟩
  dsimp only at hi hI
  by_cases h : i.val < l.length
  · refine (hs s i h hI).mono ?_
    rintro r ⟨s', j, rfl, hj, hs'⟩
    refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
    dsimp only
    rw [hs', hI, hj, List.take_append_getElem h]
  · have : i.val = l.length := by omega
    refine (he s i this).mono ?_
    rintro r rfl
    show s.val = l
    rw [hI, this, List.take_length]

/-- One step of such a loop. -/
theorem tot_step {β : Type} {l : List β} (hl : l.length ≤ Usize.max) {s : alloc.vec.Vec β} {i : Usize} (h : i.val < l.length)
    (hs : s.val = l.take i.val) {γ : Type} {x : β} (hx : x = l[i.val]) :
    Tot (do let v ← alloc.vec.Vec.push s x; let j ← i + 1#usize; ok (ControlFlow.cont (β := γ) (v, j)))
      fun r => ∃ s' j, r = .cont (s', j) ∧ j.val = i.val + 1 ∧ s'.val = s.val ++ [l[i.val]] := by
  subst hx
  exact (tot_push s _ (by rw [hs, List.length_take]; omega)).bind fun v' hv' =>
    (tot_succ i (by omega)).bind fun j hj => tot_ok ⟨_, _, rfl, hj, hv'⟩

end EnfflashVerified.New
