/-
  Generic facts for showing that Algorithm 1 never fails: saturation keeps duties, caused and
  suppressed events signed (`saturate_consistent`); events with finitely many names, the
  arity of their name and values in a finite set are finitely many (`events_fin`), and so
  their database (`toDB_fin`); the last time-point of a chain is at its end (`ends_last`).
-/
import Proof.EvOk
import Proof.Trace

namespace EnfflashVerified

variable {Voc : Draft.Vocabulary}

/-- An event as a name and its arguments. -/
def raw (ev : Draft.Event Voc.toSignature) : Draft.REv Voc := (ev.e, ev.args)

theorem raw_eq : (fun ev : Draft.Event Voc.toSignature => (ev.e, ev.args)) = raw := rfl

/-- The events of `A` of the arity of their name. -/
def toDB (A : Set (Draft.REv Voc)) : Draft.DB Voc.toSignature := {ev | (ev.e, ev.args) ∈ A}

/-- With no hidden name, the output shows all events. -/
theorem shown_empty {E : Set Voc.ℰ} {C : Set (Draft.REv Voc)} (h : Draft.InDB ∅ E C) : (Draft.shown ∅ E C h).1 = toDB C := by
  ext ev; simp [Draft.shown, toDB]

end EnfflashVerified

namespace EnfflashVerified.Keep
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (P : XProgram Voc)

/-- **Saturation keeps the duties, caused and suppressed events signed.** -/
theorem saturate_consistent (last : Bool) (len : ℕ) (T : Tables Voc) (Ω : Duties Voc) (τ : ℕ)
    (D : Set (REv Voc)) (O : Set (Duty Voc)) (hO : O ⊆ {o | ∃ k, (o, k) ∈ Ω})
    (hΩ : ∀ o ∈ Ω, Due P o.1.sign o.1.event) {s' : XState Voc} {C N : Set (REv Voc)}
    (h : Ext.Saturate P last len T Ω τ D O = some (s', C, N)) : Consistent P (s'.Ω, C, N) := by
  unfold Ext.Saturate at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨y, hy, hs', hCN⟩ := h
  have hx : Consistent P (Ω, {e | ∃ o ∈ O, o.sign = .plus ∧ o.event = e},
      {e | ∃ o ∈ O, o.sign = .minus ∧ o.event = e}) := by
    refine ⟨hΩ, ?_, ?_⟩
    · rintro e ⟨o, ho, hs, rfl⟩
      obtain ⟨k, hk⟩ := hO ho
      have := (hΩ _ hk).signed; rw [hs] at this; exact this
    · rintro e ⟨o, ho, hs, rfl⟩
      obtain ⟨k, hk⟩ := hO ho
      have := (hΩ _ hk).signed; rw [hs] at this; exact this
  have hc := sections_consistent P last len T τ D (Draft.sections P.prog.items none) (sections_items P) _ y hx hy
  rw [← hs']
  obtain ⟨Ωy, Cy, Ny⟩ := y
  simp only [Prod.mk.injEq] at hCN
  obtain ⟨rfl, rfl⟩ := hCN
  exact hc

/-- The names that rules write are finitely many. -/
theorem signed_fin (α : Sign) : {p | Signed P α p}.Finite :=
  (List.finite_toSet (P.prog.items.filterMap writes)).subset fun p ⟨r, hr, _, hw⟩ =>
    List.mem_filterMap.2 ⟨r, hr, hw⟩

theorem lists_fin {α : Type} (B : Set α) (hB : B.Finite) (n : ℕ) :
    {l : List α | l.length = n ∧ ∀ d ∈ l, d ∈ B}.Finite := by
  haveI := hB.to_subtype
  refine ((List.finite_length_eq B n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hlB⟩
  refine ⟨l.pmap Subtype.mk hlB, by simp [hl], ?_⟩
  simp [List.map_pmap]

/-- Events with names in a finite set, of the arity of their name, with values in a finite set
    are finitely many. -/
theorem events_fin (E : Set Voc.ℰ) (hE : E.Finite) (B : Set Voc.𝔻) (hB : B.Finite) :
    {e : REv Voc | e.1 ∈ E ∧ e.2.length = Voc.ι e.1 ∧ ∀ d ∈ e.2, d ∈ B}.Finite := by
  refine (hE.biUnion fun p _ => (Set.finite_singleton p).prod (lists_fin B hB (Voc.ι p))).subset ?_
  rintro ⟨p, a⟩ ⟨hp, hl, ha⟩
  exact Set.mem_biUnion hp ⟨rfl, hl, ha⟩

theorem toDB_fin {A : Set (REv Voc)} (hA : A.Finite) : (toDB A).Finite := by
  refine hA.preimage (f := fun ev : Draft.Event Voc.toSignature => (ev.e, ev.args)) ?_
  rintro ⟨e, a, h⟩ _ ⟨e', a', h'⟩ _ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rfl

end EnfflashVerified.Keep

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc)

/-- The last time-point of a chain is at the time where the chain ends. -/
theorem ends_last : ∀ {T : Tables Voc} {Ω : Duties Voc} {t₀ n : ℕ} {ts : List (TP Voc)} {T' Ω' t₁},
    Ends X T Ω t₀ n ts T' Ω' t₁ → ∀ t ∈ ts.getLast?, t.τ = t₁
  | _, _, _, _, [], _, _, _, _, _, ht => by cases ht
  | _, _, _, _, [u], _, _, _, ⟨_, ⟨_, _, e3⟩⟩, t, ht => by
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ht
    subst ht; exact e3.symm
  | _, _, _, _, u :: v :: vs, _, _, _, ⟨_, hr⟩, t, ht => by
    rw [List.getLast?_cons_cons] at ht
    exact ends_last hr t ht

end EnfflashVerified.Trace
