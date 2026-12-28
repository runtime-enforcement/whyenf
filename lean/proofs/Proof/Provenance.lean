/-
  Where the events of a run come from: an event the engine causes, or a duty it records, is
  on the name of the head of a rule of the program (`caused_head`), so an event of the output
  structure at a name that is no definition is an event of the time-point (an input or fixed
  event) or on the head of a rule (`os_event_src`).
-/
import Proof.Bridge

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc)

/-- The names of the heads of the rules of the program. -/
def Heads : Set Voc.ℰ :=
  {p | ∃ s ∈ (Draft.sections X.prog.items none), ∃ ℓ α ts dl nx c vf, Item.rule ℓ α p ts dl nx c vf ∈ s.2}

/-- The duties and caused events so far are on heads of rules. -/
def HInv (x : Acts Voc) : Prop :=
  (∀ d ∈ x.1, d.1.event.1 ∈ Heads X) ∧ (∀ e ∈ x.2.1, e.1 ∈ Heads X) ∧ ∀ e ∈ x.2.2, e.1 ∈ Heads X

variable {X}

theorem update_inv {last : Bool} {len : ℕ} {T : Tables Voc} {τ : ℕ} {D : Set (REv Voc)}
    {r : Item Voc.toNames} (hr : ∀ ℓ α p ts dl nx c vf, r = Item.rule ℓ α p ts dl nx c vf → p ∈ Heads X)
    {x : Acts Voc} (h : HInv X x) : HInv X (Ext.Update X last len T τ D r x) := by
  cases r with
  | rule ℓ α p ts dl nx c vf =>
    have hp := hr ℓ α p ts dl nx c vf rfl
    have hA : ∀ (A : Set (REv Voc)), (∀ e ∈ A, e.1 = p) → ∀ α, HInv X (happen α A x) := by
      intro A hA α
      cases α with
      | plus => exact ⟨h.1, fun e he => he.elim (h.2.1 e) (fun he => (hA e he) ▸ hp), h.2.2⟩
      | minus => exact ⟨h.1, h.2.1, fun e he => he.elim (h.2.2 e) (fun he => (hA e he) ▸ hp)⟩
    have hAe : ∀ e ∈ {e : REv Voc | ∃ v ∈ c.sem (Interp X.prog ⟨T, τ, D, x.2.1, x.2.2⟩) ∅, ∃ a,
        evalList? v ts = some a ∧ e = (p, a)}, e.1 = p := by
      rintro e ⟨v, -, a, -, rfl⟩; rfl
    have hdu : ∀ k : ℕ → DKind × ℕ, HInv X (x.1 ∪ {o | ∃ d ∈ {o : Duty Voc | ∃ v ∈ c.sem (Interp X.prog
        ⟨T, τ, D, x.2.1, x.2.2⟩) ∅, ∃ a, evalList? v ts = some a ∧ o = ⟨(p, a), α, X.excuse
          (Item.rule ℓ α p ts dl nx c vf), v⟩}, o = (d, k 0)}, x.2) := by
      intro k
      refine ⟨fun d hd => hd.elim (h.1 d) ?_, h.2⟩
      rintro ⟨d', ⟨v, -, a, -, rfl⟩, rfl⟩; exact hp
    unfold Ext.Update
    rcases dl with _ | N
    · rcases nx with _ | M
      · exact hA _ hAe α
      · exact hdu fun _ => (.tp, len + M)
    · simp only
      split
      · exact hA _ hAe α
      · exact hdu fun _ => (.ts, τ + N)
  | _ => exact h

theorem pass_inv {last : Bool} {len : ℕ} {T : Tables Voc} {τ : ℕ} {D : Set (REv Voc)} :
    ∀ {rs : List (Item Voc.toNames)}, (∀ r ∈ rs, ∀ ℓ α p ts dl nx c vf, r = Item.rule ℓ α p ts dl nx c vf → p ∈ Heads X) →
      ∀ {x : Acts Voc}, HInv X x → HInv X (Ext.pass X last len rs T τ D x)
  | [], _, _, h => h
  | r :: rs, hr, x, h => by
    unfold Ext.pass; rw [List.foldl_cons]
    exact pass_inv (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))
      (update_inv (hr r List.mem_cons_self) h)

theorem iterate_inv {f : Acts Voc → Acts Voc} (hf : ∀ x, HInv X x → HInv X (f x)) :
    ∀ k {x}, HInv X x → HInv X (f^[k] x)
  | 0, _, h => h
  | k + 1, x, h => by rw [Function.iterate_succ_apply]; exact iterate_inv hf k (hf x h)

theorem runSections_inv {last : Bool} {len : ℕ} {T : Tables Voc} {τ : ℕ} {D : Set (REv Voc)} :
    ∀ {ss : List (SecKind × List (Item Voc.toNames))}, (∀ s ∈ ss, s ∈ (Draft.sections X.prog.items none)) →
      ∀ {x y : Acts Voc}, HInv X x → Ext.runSections X last len T τ D ss x = some y → HInv X y
  | [], _, x, y, h, hr => by cases hr; exact h
  | s :: ss, hs, x, y, h, hr => by
    have hrs : ∀ r ∈ s.2, ∀ ℓ α p ts dl nx c vf, r = Item.rule ℓ α p ts dl nx c vf → p ∈ Heads X := by
      rintro r hr ℓ α p ts dl nx c vf rfl; exact ⟨s, hs s List.mem_cons_self, ℓ, α, ts, dl, nx, c, vf, hr⟩
    simp only [Ext.runSections] at hr
    cases h1 : Ext.runSection X last len s T τ D x with
    | none => simp [h1] at hr
    | some z =>
      rw [h1, Option.bind_some] at hr
      refine runSections_inv (fun s' h' => hs s' (List.mem_cons_of_mem _ h')) ?_ hr
      unfold Ext.runSection at h1
      split at h1
      · cases h1; exact pass_inv hrs h
      · unfold Draft.repeatUntilUnchanged at h1
        split at h1
        · cases h1; exact iterate_inv (fun _ h => pass_inv hrs h) _ h
        · cases h1

/-- **What `Saturate` causes, and the duties it leaves, are on heads of rules.** -/
theorem saturate_inv {last : Bool} {len : ℕ} {T : Tables Voc} {Ω : Duties Voc} {τ : ℕ}
    {D : Set (REv Voc)} {O : Set (Duty Voc)} {s : XState Voc} {C S : Set (REv Voc)}
    (hΩ : ∀ d ∈ Ω, d.1.event.1 ∈ Heads X) (hO : O ⊆ {o | ∃ k, (o, k) ∈ Ω})
    (h : Ext.Saturate X last len T Ω τ D O = some (s, C, S)) :
    (∀ d ∈ s.Ω, d.1.event.1 ∈ Heads X) ∧ (∀ e ∈ C, e.1 ∈ Heads X) ∧ ∀ e ∈ S, e.1 ∈ Heads X := by
  unfold Ext.Saturate at h
  cases h1 : Ext.runSections X last len T τ D (Draft.sections X.prog.items none)
    (Ω, {e | ∃ o ∈ O, o.sign = .plus ∧ o.event = e}, {e | ∃ o ∈ O, o.sign = .minus ∧ o.event = e}) with
  | none => simp [h1] at h
  | some y =>
    rw [h1, Option.map_some] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hs, hCS⟩ := h
    have hy := runSections_inv (fun s hs => hs) ⟨hΩ, ?_, ?_⟩ h1
    · subst hs
      have hC : C = y.2.1 := by rw [hCS]
      have hS : S = y.2.2 := by rw [hCS]
      subst hC hS; exact hy
    · rintro e ⟨o, ho, -, rfl⟩
      obtain ⟨k, hk⟩ := hO ho
      exact hΩ _ hk
    · rintro e ⟨o, ho, -, rfl⟩
      obtain ⟨k, hk⟩ := hO ho
      exact hΩ _ hk

section run
variable (X) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature} (hρ : ρ.length = ⊤)
  (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ))

/-- **Along a run, the duties and the caused events are on heads of rules.** -/
theorem run_heads : ∀ j, (∀ d ∈ (tpAt X Cau Sup hρ hall j).1.Ω, d.1.event.1 ∈ Heads X) ∧
    (∀ e ∈ CI X Cau Sup hρ hall j, e.1 ∈ Heads X) ∧ ∀ e ∈ NI X Cau Sup hρ hall j, e.1 ∈ Heads X
  | j => by
    have hΩ : ∀ d ∈ (tpAt X Cau Sup hρ hall j).1.Ω, d.1.event.1 ∈ Heads X := by
      cases j with
      | zero => rw [duties_zero]; intro d hd; exact absurd hd (Set.notMem_empty d)
      | succ j =>
        rw [duties_at]
        obtain ⟨hs, hO⟩ := sat_at X Cau Sup hρ hall j
        exact (saturate_inv (run_heads j).1 hO hs).1
    obtain ⟨hs, hO⟩ := sat_at X Cau Sup hρ hall j
    exact ⟨hΩ, (saturate_inv hΩ hO hs).2⟩

/-- **An event of the run's structure** on a name that is no definition is an event of its
    time-point or on the head of a rule. -/
theorem os_event_src {p : Voc.ℰ} (hp : ∀ d ∈ (defsOf X.prog), d.1 ≠ p) {i : ℕ}
    {ev : Draft.REv Voc} (h : ev ∈ (OS X Cau Sup hρ hall).D i) (he : ev.1 = p) :
    (p, ev.2) ∈ DI X Cau Sup hρ hall i ∨ p ∈ Heads X := by
  have h' : ev.2 ∈ Mean.RI X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall)
      (NI X Cau Sup hρ hall) i ev.1 := h
  rw [he, Mean.RI, xinterp_event _ _ hp] at h'
  rcases h' with h' | h'
  · exact .inl h'.1
  · exact .inr ((run_heads X Cau Sup hρ hall i).2.1 _ h')

end run

end EnfflashVerified.Trace
