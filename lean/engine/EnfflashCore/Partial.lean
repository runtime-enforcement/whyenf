/-
  What the engine's functions do, on programs that the compiler accepts. `Ret m p`: `m` ends, with a result that
  satisfies `p`, or because a number or a size is beyond 64 bits. `May m p` says less: if `m` returns a result, it
  satisfies `p`; `m` may also fail in any way, or run forever.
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
/-- If `m` returns, the result satisfies `p`; it may also fail or run forever. -/
def May {α : Type u} (m : Result α) (p : α → Prop) : Prop :=
  DWLP anyEffect m (fun x _ => p x) ()

unseal Result in
theorem may_ok {α : Type u} {x : α} {p : α → Prop} : May (ok x) p ↔ p x := by
  unfold May ok
  exact DWLP.ret_iff

unseal Result in
theorem may_fail {α : Type u} {e : Error} {p : α → Prop} : May (fail e) p := by
  unfold May
  rw [Result.fail_eq_vis]
  exact DWLP.vis trivial

unseal Result in
theorem May.mono {α : Type u} {m : Result α} {p q : α → Prop} (h : May m p)
    (hpq : ∀ x, p x → q x) : May m q :=
  DWLP.mono h fun x _ => hpq x

unseal Result in
theorem May.sbind {α : Type u} {β : Type v} {m : Result α} {k : α → Result β} {p : α → Prop}
    {q : β → Prop} (h : May m p) (hk : ∀ x, p x → May (k x) q) : May (Std.bind m k) q := by
  unfold May at *
  exact DWLP.bind (k := k) h fun x _ hx => hk x hx

theorem May.bind {α β : Type u} {m : Result α} {k : α → Result β} {p : α → Prop} {q : β → Prop}
    (h : May m p) (hk : ∀ x, p x → May (k x) q) : May (do let x ← m; k x) q :=
  h.sbind hk

unseal Result in
theorem may_admissible {α : Type u} (p : α → Prop) : admissible fun m : Result α => May m p :=
  DWLP.admissible anyEffect _ ()

theorem May.loop {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)}
    (inv : α → Prop) (post : β → Prop)
    (hb : ∀ x, inv x → May (body x) fun r => match r with
      | .done y => post y
      | .cont x' => inv x')
    {x : α} (hx : inv x) : May (loop body x) post := by
  refine loop.fixpoint_induct body (fun l => ∀ x, inv x → May (l x) post) ?_ ?_ x hx
  · refine admissible_pi _ fun y => admissible_pi _ fun _ => ?_
    exact admissible_apply (fun _ m => May m post) y (may_admissible post)
  · intro l hl y hy
    refine (hb y hy).sbind ?_
    intro r hr
    cases r with
    | cont x' => exact hl x' hr
    | done z => exact may_ok.2 hr

unseal Result in
theorem may_of_spec {α : Type u} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : May m p := by
  refine DWP.induction (θ := WP.effectWP) (P := fun m _ => May m p) ?_ ?_ h
  · intro x _ hx
    exact (DWLP.ret_iff (θ := anyEffect)).2 hx
  · intro e k _ hk
    exact DWLP.vis trivial

unseal Result in
theorem May.and {α : Type u} {m : Result α} {p q : α → Prop} (h : May m p) (h' : May m q) :
    May m fun x => p x ∧ q x :=
  DWLP.and_iff.2 ⟨h, h'⟩

unseal Result in
/-- Of a result of which nothing is known, nothing need be shown. -/
theorem may_true {α : Type u} (m : Result α) : May m fun _ => True := by
  unfold May
  induction m using ITree.cases with
  | ret r => exact DWLP.ret_iff.2 trivial
  | div => exact DWLP.div
  | vis e k => exact DWLP.vis trivial

unseal Result in
/-- `May`, written out. -/
theorem may_of_eq_ok {α : Type u} {m : Result α} {p : α → Prop} (h : ∀ x, m = ok x → p x) : May m p := by
  unfold May
  induction m using ITree.cases with
  | ret r => exact DWLP.ret_iff.2 (h r rfl)
  | div => exact DWLP.div
  | vis e k => exact DWLP.vis trivial

theorem May.eq_ok {α : Type u} {m : Result α} {p : α → Prop} (h : May m p) {x : α}
    (hx : m = ok x) : p x := by
  subst hx; exact may_ok.1 h


theorem mgo {α β : Type u} {m : Result α} {x : α} {k : α → Result β} {p : β → Prop}
    (hm : m = ok x) (h : May (k x) p) : May (do let y ← m; k y) p := by
  subst hm
  exact (may_ok (p := fun y => y = x)).2 rfl |>.bind fun y hy => hy ▸ h

theorem may_if {β : Type u} {c : Prop} [Decidable c] {m m' : Result β} {p : β → Prop}
    (h : c → May m p) (h' : ¬ c → May m' p) : May (if c then m else m') p := by
  by_cases hc : c
  · rw [if_pos hc]; exact h hc
  · rw [if_neg hc]; exact h' hc

/-! ### Total correctness, but for numbers and sizes beyond 64 bits -/

/-- The errors that the proofs allow: a number or a size beyond 64 bits. Every other error (an index out of range,
    a panic, an assertion that does not hold) has to be proved impossible. -/
def Stop : Error → Prop
  | .integerOverflow | .maximumSizeExceeded => True
  | _ => False

/-- A failure with an error of `Stop` satisfies anything, any other nothing. -/
@[reducible] def stopEffect : EffectWP RustEffect where
  State := Unit
  wp | .fail e, _, _ => Stop e

instance : EffectWP.Monotonic stopEffect where
  wp_monotonic := by rintro ⟨e⟩ C C' - s h; exact h

instance : EffectWP.Conjunctive stopEffect where
  wp_conj := by rintro ⟨e⟩ s D ⟨C, hC⟩ h; exact h C hC

unseal Result in
/-- `m` ends: it returns a result that satisfies `p`, or fails because a number or a size is beyond 64 bits. -/
def Ret {α : Type u} (m : Result α) (p : α → Prop) : Prop :=
  DWP stopEffect m (fun x _ => p x) ()

unseal Result in
theorem ret_ok {α : Type u} {x : α} {p : α → Prop} : Ret (ok x) p ↔ p x := by
  unfold Ret ok
  exact DWP.ret_iff

unseal Result in
theorem ret_fail {α : Type u} {e : Error} {p : α → Prop} (h : Stop e := by exact True.intro) : Ret (fail e) p := by
  unfold Ret
  rw [Result.fail_eq_vis]
  exact DWP.vis h

unseal Result in
theorem Ret.mono {α : Type u} {m : Result α} {p q : α → Prop} (h : Ret m p)
    (hpq : ∀ x, p x → q x) : Ret m q :=
  DWP.mono h fun x _ => hpq x

unseal Result in
theorem Ret.sbind {α : Type u} {β : Type v} {m : Result α} {k : α → Result β} {p : α → Prop}
    {q : β → Prop} (h : Ret m p) (hk : ∀ x, p x → Ret (k x) q) : Ret (Std.bind m k) q := by
  unfold Ret at *
  exact DWP.bind (k := k) h fun x _ hx => hk x hx

theorem Ret.bind {α β : Type u} {m : Result α} {k : α → Result β} {p : α → Prop} {q : β → Prop}
    (h : Ret m p) (hk : ∀ x, p x → Ret (k x) q) : Ret (do let x ← m; k x) q :=
  h.sbind hk

/-- A loop with the invariant `inv`, which ends because `μ` decreases. -/
theorem Ret.loop {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)}
    (inv : α → Prop) (μ : α → ℕ) (post : β → Prop)
    (hb : ∀ x, inv x → Ret (body x) fun r => match r with
      | .done y => post y
      | .cont x' => inv x' ∧ μ x' < μ x)
    {x : α} (hx : inv x) : Ret (loop body x) post := by
  generalize hn : μ x = n
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rw [Std.loop.eq_1]
    refine (hb x hx).sbind ?_
    intro r hr
    cases r with
    | cont x' => exact ih _ hr.2 hr.1 rfl
    | done z => exact ret_ok.2 hr

unseal Result in
theorem ret_of_spec {α : Type u} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : Ret m p := by
  refine DWP.induction (θ := WP.effectWP) (P := fun m _ => Ret m p) ?_ ?_ h
  · intro x _ hx
    exact (DWP.ret_iff (θ := stopEffect)).2 hx
  · intro e k _ hk
    exact hk.elim

unseal Result in
/-- `Ret`, written out. -/
theorem ret_iff {α : Type u} {m : Result α} {p : α → Prop} :
    Ret m p ↔ (∃ x, m = ok x ∧ p x) ∨ ∃ e, m = fail e ∧ Stop e := by
  constructor
  · intro h
    unfold Ret at h
    induction m using ITree.cases with
    | ret r => exact .inl ⟨r, rfl, DWP.ret_iff.1 h⟩
    | div => exact (DWP.div_false h).elim
    | vis e k =>
      obtain ⟨e⟩ := e
      refine .inr ⟨e, ?_, DWP.vis_view h⟩
      rw [Result.fail_eq_vis]
      unfold Result.vis
      congr 1; funext x; exact PEmpty.elim x
  · rintro (⟨x, rfl, h⟩ | ⟨e, rfl, h⟩)
    · exact ret_ok.2 h
    · exact ret_fail h

theorem Ret.may {α : Type u} {m : Result α} {p : α → Prop} (h : Ret m p) : May m p := by
  rcases ret_iff.1 h with ⟨x, rfl, hx⟩ | ⟨e, rfl, -⟩
  · exact may_ok.2 hx
  · exact may_fail

/-- Both hold of what `m` returns. -/
theorem Ret.and {α : Type u} {m : Result α} {p q : α → Prop} (h : Ret m p) (h' : May m q) :
    Ret m fun x => p x ∧ q x := by
  rcases ret_iff.1 h with ⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩
  · exact ret_ok.2 ⟨hx, may_ok.1 h'⟩
  · exact ret_fail he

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
