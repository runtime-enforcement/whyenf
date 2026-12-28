/-
  A property `Q` of events that every effect of a rule has (`EffOk`) holds of every duty,
  caused and suppressed event that saturation leaves, if it holds of those it starts from
  (`saturate_evOk`). With `Q` the right arity, the events caused and suppressed are events
  of the signature.
-/
import Proof.Keep

namespace EnfflashVerified.Keep
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (P : XProgram Voc) (Q : REv Voc → Prop)

def EvOk (x : Acts Voc) : Prop := (∀ o ∈ x.1, Q o.1.event) ∧ (∀ e ∈ x.2.1, Q e) ∧ ∀ e ∈ x.2.2, Q e

/-- Every effect of a rule of `P` has `Q`. -/
def EffOk : Prop := ∀ ℓ α p ts delay next c φ, Item.rule ℓ α p ts delay next c φ ∈ P.prog.items →
  ∀ (v : Val Voc) a, evalList? v ts = some a → Q (p, a)

variable {P Q} (hQ : EffOk P Q)
include hQ

theorem update_evOk (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (r : Item Voc.toNames) (hr : r ∈ P.prog.items) (x : Acts Voc) (h : EvOk Q x) :
    EvOk Q (Update P last len T τ D r x) := by
  obtain ⟨hΩ, hC, hS⟩ := h
  cases r with
  | rule ℓ α p ts delay next c φ =>
    have hA : ∀ e ∈ {e : REv Voc | ∃ v ∈ Clause.sem (Interp P.prog ⟨T, τ, D, x.2.1, x.2.2⟩) ∅ c,
        ∃ a, evalList? v ts = some a ∧ e = (p, a)}, Q e := by
      rintro e ⟨v, _, a, ha, rfl⟩; exact hQ _ _ _ _ _ _ _ _ hr v a ha
    have hhap : ∀ α', EvOk Q (happen α' {e : REv Voc | ∃ v ∈ Clause.sem (Interp P.prog
        ⟨T, τ, D, x.2.1, x.2.2⟩) ∅ c, ∃ a, evalList? v ts = some a ∧ e = (p, a)} x) := by
      intro α'
      cases α'
      · exact ⟨hΩ, fun e he => he.elim (hC e) (hA e), hS⟩
      · exact ⟨hΩ, hC, fun e he => he.elim (hS e) (hA e)⟩
    have hduty : ∀ k : DKind × ℕ, EvOk Q (x.1 ∪ {o | ∃ d ∈ {o : Duty Voc | ∃ v ∈ Clause.sem (Interp P.prog
        ⟨T, τ, D, x.2.1, x.2.2⟩) ∅ c, ∃ a, evalList? v ts = some a ∧
          o = ⟨(p, a), α, P.excuse (.rule ℓ α p ts delay next c φ), v⟩}, o = (d, k)}, x.2) := by
      intro k
      refine ⟨?_, hC, hS⟩
      rintro o (ho | ⟨d, ⟨v, _, a, ha, rfl⟩, rfl⟩)
      · exact hΩ o ho
      · exact hQ _ _ _ _ _ _ _ _ hr v a ha
    cases delay with
    | none =>
      cases next with
      | none => exact hhap α
      | some N => exact hduty _
    | some N =>
      simp only [Ext.Update]
      split
      · exact hhap α
      · exact hduty _
  | _ => exact ⟨hΩ, hC, hS⟩

theorem pass_evOk (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) :
    ∀ (rs : List (Item Voc.toNames)), (∀ r ∈ rs, r ∈ P.prog.items) → ∀ x, EvOk Q x →
      EvOk Q (pass P last len rs T τ D x)
  | [], _, _, h => h
  | r :: rs, hrs, x, h => pass_evOk last len T τ D rs
      (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _
      (update_evOk hQ last len T τ D r (hrs r List.mem_cons_self) x h)

theorem sections_evOk (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) :
    ∀ (ss : List (SecKind × List (Item Voc.toNames))), (∀ s ∈ ss, ∀ r ∈ s.2, r ∈ P.prog.items) →
      ∀ x y, EvOk Q x → runSections P last len T τ D ss x = some y → EvOk Q y
  | [], _, x, y, h, hs => by cases hs; exact h
  | s :: ss, hss, x, y, h, hs => by
    simp only [Ext.runSections, Option.bind_eq_some_iff] at hs
    obtain ⟨z, hz, hy⟩ := hs
    have hin : ∀ r ∈ s.2, r ∈ P.prog.items := hss s List.mem_cons_self
    have hpass : ∀ w, EvOk Q w → EvOk Q (pass P last len s.2 T τ D w) :=
      fun w hw => pass_evOk hQ last len T τ D s.2 hin w hw
    have hz' : EvOk Q z := by
      unfold Ext.runSection at hz
      split at hz
      · cases hz; exact hpass x h
      · obtain ⟨⟨k, rfl⟩, _⟩ := Paper.repeat_spec hz
        have hit : ∀ k w, EvOk Q w → EvOk Q ((pass P last len s.2 T τ D)^[k] w) := by
          intro k
          induction k with
          | zero => intro w hw; exact hw
          | succ k ih => intro w hw; rw [Function.iterate_succ_apply]; exact ih _ (hpass w hw)
        exact hit k x h
    exact sections_evOk last len T τ D ss
      (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')) z y hz' hy

/-- **Saturation keeps `Q`** of duties, caused and suppressed events. -/
theorem saturate_evOk (last : Bool) (len : ℕ) (T : Tables Voc) (Ω : Duties Voc) (τ : ℕ)
    (D : Set (REv Voc)) (O : Set (Duty Voc)) (hO : O ⊆ {o | ∃ k, (o, k) ∈ Ω})
    (hΩ : ∀ o ∈ Ω, Q o.1.event) {s' : XState Voc} {C N : Set (REv Voc)}
    (h : Ext.Saturate P last len T Ω τ D O = some (s', C, N)) :
    (∀ o ∈ s'.Ω, Q o.1.event) ∧ (∀ e ∈ C, Q e) ∧ ∀ e ∈ N, Q e := by
  unfold Ext.Saturate at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨y, hy, hs', hCN⟩ := h
  have hx : EvOk Q (Ω, {e | ∃ o ∈ O, o.sign = .plus ∧ o.event = e},
      {e | ∃ o ∈ O, o.sign = .minus ∧ o.event = e}) := by
    refine ⟨hΩ, ?_, ?_⟩ <;>
    · rintro e ⟨o, ho, _, rfl⟩
      obtain ⟨k, hk⟩ := hO ho
      exact hΩ _ hk
  have hc := sections_evOk hQ last len T τ D (Draft.sections P.prog.items none) (sections_items P) _ y hx hy
  rw [← hs']
  obtain ⟨Ωy, Cy, Ny⟩ := y
  simp only [Prod.mk.injEq] at hCN
  obtain ⟨rfl, rfl⟩ := hCN
  exact hc

end EnfflashVerified.Keep
