/-
  Partial correctness: `m ⟹ p` means that if `m` returns a result, it satisfies `p`.
  `m` may also fail (panic) or not terminate.
-/
import EnfflashCore.TableLookup

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Data.Coinductive
open Lean.Order

/-- Effects (failures) satisfy anything. -/
@[reducible] def anyEffect : EffectWP RustEffect where
  State := Unit
  wp _ _ _ := True

instance : EffectWP.Monotonic anyEffect where
  wp_monotonic _ := fun _ => trivial

instance : EffectWP.Conjunctive anyEffect where
  wp_conj := by intros; trivial

unseal Result in
def Ret {α : Type u} (m : Result α) (p : α → Prop) : Prop :=
  DWLP anyEffect m (fun x _ => p x) ()

unseal Result in
theorem ret_ok {α : Type u} {x : α} {p : α → Prop} : Ret (ok x) p ↔ p x := by
  unfold Ret ok
  exact DWLP.ret_iff

unseal Result in
theorem ret_fail {α : Type u} {e : Error} {p : α → Prop} : Ret (fail e) p := by
  unfold Ret
  rw [Result.fail_eq_vis]
  exact DWLP.vis trivial

unseal Result in
theorem Ret.mono {α : Type u} {m : Result α} {p q : α → Prop} (h : Ret m p)
    (hpq : ∀ x, p x → q x) : Ret m q :=
  DWLP.mono h fun x _ => hpq x

unseal Result in
theorem Ret.sbind {α : Type u} {β : Type v} {m : Result α} {k : α → Result β} {p : α → Prop}
    {q : β → Prop} (h : Ret m p) (hk : ∀ x, p x → Ret (k x) q) : Ret (Std.bind m k) q := by
  unfold Ret at *
  exact DWLP.bind (k := k) h fun x _ hx => hk x hx

theorem Ret.bind {α β : Type u} {m : Result α} {k : α → Result β} {p : α → Prop} {q : β → Prop}
    (h : Ret m p) (hk : ∀ x, p x → Ret (k x) q) : Ret (do let x ← m; k x) q :=
  h.sbind hk

unseal Result in
theorem ret_admissible {α : Type u} (p : α → Prop) : admissible fun m : Result α => Ret m p :=
  DWLP.admissible anyEffect _ ()

theorem Ret.loop {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)}
    (inv : α → Prop) (post : β → Prop)
    (hb : ∀ x, inv x → Ret (body x) fun r => match r with
      | .done y => post y
      | .cont x' => inv x')
    {x : α} (hx : inv x) : Ret (loop body x) post := by
  refine loop.fixpoint_induct body (fun l => ∀ x, inv x → Ret (l x) post) ?_ ?_ x hx
  · refine admissible_pi _ fun y => admissible_pi _ fun _ => ?_
    exact admissible_apply (fun _ m => Ret m post) y (ret_admissible post)
  · intro l hl y hy
    refine (hb y hy).sbind ?_
    intro r hr
    cases r with
    | cont x' => exact hl x' hr
    | done z => exact ret_ok.2 hr

unseal Result in
theorem ret_of_spec {α : Type u} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : Ret m p := by
  refine DWP.induction (θ := WP.effectWP) (P := fun m _ => Ret m p) ?_ ?_ h
  · intro x _ hx
    exact (DWLP.ret_iff (θ := anyEffect)).2 hx
  · intro e k _ hk
    exact DWLP.vis trivial

unseal Result in
theorem Ret.and {α : Type u} {m : Result α} {p q : α → Prop} (h : Ret m p) (h' : Ret m q) :
    Ret m fun x => p x ∧ q x :=
  DWLP.and_iff.2 ⟨h, h'⟩

unseal Result in
/-- Of a result of which nothing is known, nothing need be shown. -/
theorem ret_true {α : Type u} (m : Result α) : Ret m fun _ => True := by
  unfold Ret
  induction m using ITree.cases with
  | ret r => exact DWLP.ret_iff.2 trivial
  | div => exact DWLP.div
  | vis e k => exact DWLP.vis trivial

unseal Result in
/-- `Ret`, written out. -/
theorem ret_of_eq_ok {α : Type u} {m : Result α} {p : α → Prop} (h : ∀ x, m = ok x → p x) : Ret m p := by
  unfold Ret
  induction m using ITree.cases with
  | ret r => exact DWLP.ret_iff.2 (h r rfl)
  | div => exact DWLP.div
  | vis e k => exact DWLP.vis trivial

theorem Ret.eq_ok {α : Type u} {m : Result α} {p : α → Prop} (h : Ret m p) {x : α}
    (hx : m = ok x) : p x := by
  subst hx; exact ret_ok.1 h

/-! ### Going through a function body -/

theorem rgo {α β : Type u} {m : Result α} {x : α} {k : α → Result β} {p : β → Prop}
    (hm : m = ok x) (h : Ret (k x) p) : Ret (do let y ← m; k y) p := by
  subst hm
  exact (ret_ok (p := fun y => y = x)).2 rfl |>.bind fun y hy => hy ▸ h

theorem rgo_if {β : Type u} {c : Prop} [Decidable c] {m m' : Result β} {p : β → Prop}
    (h : c → Ret m p) (h' : ¬ c → Ret m' p) : Ret (if c then m else m') p := by
  by_cases hc : c
  · rw [if_pos hc]; exact h hc
  · rw [if_neg hc]; exact h' hc

end EnfflashCore
