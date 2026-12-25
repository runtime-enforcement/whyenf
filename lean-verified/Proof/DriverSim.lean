/-
  **The driver loop runs Algorithm 1** (steps 3–7 of the plan in `README.md`): the engine's
  `act` is one `ν` step (`acts_sim`), `react` one `μ` step (`react_sim`), with the enforcer
  `enforcer X Cau Sup` of `Spec/Enforce.lean`.
-/
import Proof.DriverBasics

namespace EnfflashVerified
open Paper Paper.Enforcer Aeneas Aeneas.Std enfflash_core enfflash_core.engine EnfflashCore

section
variable {R : Type} {G : Setup R V}

/-- The output time-points `outs` are the visible part of the elements of `σ`. -/
def OutsOf (l : Efc.Core.Loaded) (outs : List OutTP) (σ : Trace G.S.voc.toSignature) : Prop :=
  ∃ L, σ.seq = .fin L ∧
    L.map (fun p => (p.1, visible l (Event.raw '' p.2))) = outs.map (fun o => (o.ts, o.db))

/-- The driver `d`, with the output `outs`, is at the state `st` of Algorithm 1. -/
def DRel (l : Efc.Core.Loaded) (t₀ τ : ℕ) (st : Option (Ext.XState G.S.voc) × Trace G.S.voc.toSignature)
    (d : Driver R) (outs : List OutTP) : Prop :=
  ∃ xs, st.1 = some xs ∧ StateIs G t₀ τ d.output xs d.engine ∧ flen st.2 = d.output ∧ OutsOf l outs st.2

/-- Algorithm 1 has not failed. -/
def GoodS {α β : Type} (o : Option (Option α × β)) : Prop := ∃ st, o = some st ∧ st.1.isSome

theorem len_eq_flen {Sig : Signature} {σ : Trace Sig} {L} (h : σ.seq = .fin L) : σ.len = flen σ := by
  simp [Trace.len, Trace.length, h, Seq.length, flen]

theorem snoc_seq {Sig : Signature} {σ σ' : Trace Sig} {L} (hL : σ.seq = .fin L) {τ : ℕ} {D : DB Sig}
    (h : σ.snoc? τ D = some σ') : σ'.seq = .fin (L ++ [(τ, D)]) := by
  obtain ⟨hp, hl, hg, l', hl'⟩ := snoc?_spec h
  rw [hl']
  rw [flen_of_fin hl', flen_of_fin hL] at hl
  rw [flen_of_fin hL, hl'] at hg
  congr 1
  apply List.ext_getElem?
  intro j
  by_cases hj : j < L.length
  · have := hp j L[j] (by rw [hL]; simp [Seq.get?, hj])
    rw [hl'] at this
    simp only [Seq.get?] at this
    rw [this, List.getElem?_append_left hj]; simp [hj]
  · by_cases hj' : j = L.length
    · subst hj'; simp only [Seq.get?] at hg; rw [hg]; simp
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem raw_toDB {Voc : Vocabulary} {C : Set (REv Voc)} {E : Set Voc.ℰ} (h : REv.InDB C E) :
    Event.raw '' REv.toDB C = C := by
  ext x
  constructor
  · rintro ⟨ev, hev, rfl⟩; exact hev
  · intro hx
    exact ⟨⟨x.1, x.2, (h x hx).2⟩, hx, rfl⟩

end

section
variable {R F : Type} (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {G : Setup R V}
  (hR : Rowlike I G.cells) {funs : F} (hf : Lawful J funs G.S) (hG : Good G)
  {X : Ext.XProgram G.S.voc} (hX : ProgramIs G X) (l : Efc.Core.Loaded) (Cau Sup : Set U32)

theorem proLoop_none : ∀ (ts : List ℕ) (σ : Trace G.S.voc.toSignature) st,
    (enforcer X Cau Sup).proLoop ts (none, σ) = some st → st.1 = none
  | [], σ, st, h => by cases h; rfl
  | t :: ts, σ, st, h => by
    simp only [proLoop] at h
    exact proLoop_none ts σ st h

theorem goodS_none {ts : List ℕ} {σ : Trace G.S.voc.toSignature} :
    ¬ GoodS ((enforcer X Cau Sup).proLoop ts (none, σ)) := by
  rintro ⟨st, h, hs⟩
  rw [proLoop_none (X := X) (Cau := Cau) (Sup := Sup) ts σ st h] at hs; cases hs

include hR hf hG hX

variable (hInA : ∀ n (ev : alloc.vec.Vec (U32 × R)),
      ev.val.map (fun y => (y.1, G.cells y.2)) = outTpEv l n → InputIs G (fixedEvents X n) ev)
include hInA

/-- **One `act` is one `ν` step.** -/
theorem act_step (t₀ a τ : ℕ) (xs : Ext.XState G.S.voc) (σ : Trace G.S.voc.toSignature) (d : Driver R)
    (outs : List OutTP) (zs : List ℕ) (h : DRel l t₀ τ (some xs, σ) d outs) (ht : t₀ ≤ a) (hτ : τ ≤ a)
    (hg : GoodS ((enforcer X Cau Sup).proLoop (a :: zs) (some xs, σ))) :
    Ret (driverAct K I J G.cells l G.prog funs d a) fun r =>
      r.1.now = d.now ∧ r.1.received = d.received ∧ ∃ st' τ', τ' ≤ a ∧
        GoodS ((enforcer X Cau Sup).proLoop zs st') ∧
        (∀ zs', (enforcer X Cau Sup).proLoop (a :: zs') (some xs, σ) = (enforcer X Cau Sup).proLoop zs' st') ∧
        DRel l (a + 1) τ' st' r.1 (outs ++ r.2) := by
  obtain ⟨xs, hs, hst, hfl, L, hL, hout⟩ := h
  simp only [Option.some.injEq] at hs; subst hs
  have hlen : σ.len = d.output := (len_eq_flen hL).trans hfl
  unfold driverAct
  refine (ret_u64Of a).bind fun now hnow => ?_
  refine (ret_rows hR _).bind fun rs hrs => ?_
  refine (ret_vecOf rs).bind fun evs hevs => ?_
  have hD : InputIs G (fixedEvents X d.output) evs := hInA _ _ (by rw [hevs]; exact hrs)
  refine (act_spec K I J hR hf hG hX hst now (by omega) (by omega) hD).bind ?_
  rintro ⟨b, e⟩ (⟨hb, hnu, τ', hτ', hst'⟩ | ⟨hb, s', C, N, hnu, hst', hC, hN⟩)
  · -- nothing inserted
    simp only at hb; subst hb
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hnow] at hnu hτ' hst'
    refine ret_ok.2 ⟨rfl, rfl, (some xs, σ), τ', hτ', ?_, fun zs' => ?_, xs, rfl, hst', hfl, L, hL, by simpa using hout⟩
    · simpa only [proLoop, enforcer, hlen, hnu] using hg
    · simp only [proLoop, enforcer, hlen, hnu]
  · -- a time-point inserted
    simp only at hb; subst hb
    simp only [↓reduceIte]
    rw [hnow] at hnu hst'
    by_cases hin : REv.InDB C Cau
    · have hstep : ∀ zs', (enforcer X Cau Sup).proLoop (a :: zs') (some xs, σ) =
          (σ.snoc? a (REv.toDB C)).bind fun σ' => (enforcer X Cau Sup).proLoop zs' (some s', σ') := by
        intro zs'
        simp only [proLoop, enforcer, hlen, hnu, dif_pos hin]
      rw [hstep] at hg
      obtain ⟨stE, hE, hEs⟩ := hg
      obtain ⟨σ', hσ', hrest⟩ := Option.bind_eq_some_iff.1 hE
      have hL' := snoc_seq hL hσ'
      refine ret_ok.2 ⟨rfl, rfl, (some s', σ'), a, le_rfl, ⟨stE, hrest, hEs⟩, fun zs' => by rw [hstep, hσ']; rfl,
        s', rfl, hst', ?_, L ++ [(a, REv.toDB C)], hL', ?_⟩
      · show flen σ' = d.output + 1
        rw [flen_of_fin hL', List.length_append, ← flen_of_fin hL, hfl]; rfl
      · simp only [List.map_append, hout, List.map_cons, List.map_nil, raw_toDB hin, hC]
    · exfalso
      have hstep : (enforcer X Cau Sup).proLoop (a :: zs) (some xs, σ) =
          (enforcer X Cau Sup).proLoop zs (none, σ) := by
        simp only [proLoop, enforcer, hlen, hnu, dif_neg hin]
      rw [hstep] at hg
      exact goodS_none (X := X) (Cau := Cau) (Sup := Sup) hg

/-- **`act` is one `ν` step**, for each `t` of a range. -/
theorem acts_sim :
    ∀ (m t₀ a τ : ℕ) (st : Option (Ext.XState G.S.voc) × Trace G.S.voc.toSignature) (d : Driver R)
      (outs : List OutTP) (ys : List ℕ), DRel l t₀ τ st d outs → t₀ ≤ a → τ ≤ a →
      GoodS ((enforcer X Cau Sup).proLoop (List.range' a m ++ ys) st) →
      Ret (driverActs K I J G.cells l G.prog funs (List.range' a m) d) fun r =>
        ∃ st' t₁ τ', t₁ ≤ a + m ∧ τ' ≤ a + m ∧ (enforcer X Cau Sup).proLoop (List.range' a m) st = some st' ∧
          GoodS ((enforcer X Cau Sup).proLoop ys st') ∧
          DRel l t₁ τ' st' r.1 (outs ++ r.2) ∧ r.1.now = d.now ∧ r.1.received = d.received
  | 0, t₀, a, τ, st, d, outs, ys, h, ht, hτ, hg =>
    ret_ok.2 ⟨st, t₀, τ, by omega, by omega, rfl, by simpa using hg, by simpa using h, rfl, rfl⟩
  | m + 1, t₀, a, τ, ⟨s, σ⟩, d, outs, ys, h, ht, hτ, hg => by
    obtain ⟨xs, hs, -⟩ := id h
    simp only at hs; subst hs
    rw [List.range'_succ] at hg ⊢
    rw [List.cons_append] at hg
    unfold driverActs
    refine (act_step K I J hR hf hG hX l Cau Sup hInA t₀ a τ xs σ d outs _ h ht hτ hg).bind ?_
    rintro ⟨d1, o1⟩ ⟨hn1, hr1, st1, τ1, hτ1, hg1, heq, hrel⟩
    refine (acts_sim m (a + 1) (a + 1) τ1 st1 d1 (outs ++ o1) ys hrel le_rfl (by omega) hg1).bind ?_
    rintro ⟨d2, o2⟩ ⟨st2, t₂, τ2, h0, h1, h2, h3, h4, h5, h6⟩
    refine ret_ok.2 ⟨st2, t₂, τ2, by omega, by omega, (heq _).trans h2, h3, ?_, h5.trans hn1, h6.trans hr1⟩
    simpa [List.append_assoc] using h4

/-- **Ticks before the first time-point**: `act` on the initial state does nothing. -/
theorem acts_init : ∀ (m t₀ a τ : ℕ) (d : Driver R), StateIs G t₀ τ 0 ⟨fun _ => ∅, ∅⟩ d.engine → d.output = 0 →
      t₀ ≤ a → τ ≤ a →
      Ret (driverActs K I J G.cells l G.prog funs (List.range' a m) d) fun r =>
        r.2 = [] ∧ r.1.output = 0 ∧
          (∃ t₁ τ', t₁ ≤ a + m ∧ τ' ≤ a + m ∧ StateIs G t₁ τ' 0 ⟨fun _ => ∅, ∅⟩ r.1.engine) ∧
          r.1.now = d.now ∧ r.1.received = d.received
  | 0, t₀, a, τ, d, h, h0, ht, hτ => ret_ok.2 ⟨rfl, h0, ⟨t₀, τ, by omega, by omega, h⟩, rfl, rfl⟩
  | m + 1, t₀, a, τ, d, h, h0, ht, hτ => by
    rw [List.range'_succ]
    unfold driverActs driverAct
    rw [← h0] at h
    refine Ret.bind (p := fun r => r.2 = [] ∧ r.1.output = 0 ∧
      (∃ τ', τ' ≤ a ∧ StateIs G (a + 1) τ' 0 ⟨fun _ => ∅, ∅⟩ r.1.engine) ∧ r.1.now = d.now ∧ r.1.received = d.received) ?_ ?_
    · refine (ret_u64Of a).bind fun now hnow => ?_
      refine (ret_rows hR _).bind fun rs hrs => ?_
      refine (ret_vecOf rs).bind fun evs hevs => ?_
      have hD : InputIs G (fixedEvents X d.output) evs := hInA _ _ (by rw [hevs]; exact hrs)
      refine (act_spec K I J hR hf hG hX h now (by omega) (by omega) hD).bind ?_
      have hnu0 : ∀ D, Ext.nu X ⟨fun _ => ∅, ∅⟩ d.output now.val D = some (⟨fun _ => ∅, ∅⟩, none) := by
        intro D; unfold Ext.nu Ext.required; simp
      rintro ⟨b, e⟩ (⟨hb, hnu, τ', hτ', hst'⟩ | ⟨hb, s', C, N, hnu, hst', hC, hN⟩)
      · simp only at hb; subst hb
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hnow] at hτ' hst'
        exact ret_ok.2 ⟨rfl, h0, ⟨τ', hτ', by rw [← h0]; exact hst'⟩, rfl, rfl⟩
      · rw [hnu0] at hnu; cases hnu
    · rintro ⟨d1, o1⟩ ⟨ho1, hd1, ⟨τ1, hτ1, hst1⟩, hn1, hr1⟩
      refine (acts_init m (a + 1) (a + 1) τ1 d1 hst1 hd1 le_rfl (by omega)).bind ?_
      rintro ⟨d2, o2⟩ ⟨ho2, hd2, ⟨t₂, τ2, ht2, hτ2, hst2⟩, hn2, hr2⟩
      simp only at ho1 ho2
      refine ret_ok.2 ⟨by simp [ho1, ho2], hd2, ⟨t₂, τ2, by omega, by omega, hst2⟩,
        hn2.trans hn1, hr2.trans hr1⟩

end

/-! ### `μ` -/

section
variable {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup)

/-- The first half of an iteration of Algorithm 1: `μ`, and the time-point it outputs. -/
noncomputable def mu1 (τ : ℕ) (D : DB Sig) : E.𝒮 × Trace Sig → Option (E.𝒮 × Trace Sig)
  | (s, σ) => match E.μ s σ τ D with
    | (s', C, S) => (σ.snoc? τ ((D \ S.1) ∪ C.1)).map fun σ' => (s', σ')

theorem iter_eq (ρ : Trace Sig) (i : ℕ) (st : E.𝒮 × Trace Sig) :
    E.iter ρ i st = (mu1 E (ρ.τ i) (ρ.D i) st).bind (E.proLoop (proRange ρ i)) := by
  obtain ⟨s, σ⟩ := st
  simp only [iter, mu1]
  cases σ.snoc? (ρ.τ i) _ <;> rfl

end

theorem raw_diff_union {Voc : Vocabulary} (A B C : Set (Event Voc.toSignature)) :
    Event.raw '' ((A \ B) ∪ C) = (Event.raw '' A \ Event.raw '' B) ∪ Event.raw '' C := by
  have hinj : Function.Injective (Event.raw (Voc := Voc)) := by
    intro x y h; simp only [Event.raw, Prod.mk.injEq] at h; exact Event.ext h.1 h.2
  rw [Set.image_union, Set.image_diff hinj]

section
variable {R F : Type} (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {G : Setup R V}
  (hR : Rowlike I G.cells) {funs : F} (hf : Lawful J funs G.S) (hG : Good G)
  {X : Ext.XProgram G.S.voc} (hX : ProgramIs G X) (l : Efc.Core.Loaded) (Cau Sup : Set U32)
include hR hf hG hX

/-- **One `react` is one `μ` step.** -/
theorem react_step (t₀ τ now : ℕ) (xs : Ext.XState G.S.voc) (σ : Trace G.S.voc.toSignature) (d : Driver R)
    (outs o : List OutTP) (Dρ : DB G.S.voc.toSignature) (Dl : List (U32 × List V))
    (hDl : Event.raw '' Dρ = {x | x ∈ Dl})
    (hIn : ∀ n (ev : alloc.vec.Vec (U32 × R)), ev.val.map (fun y => (y.1, G.cells y.2)) = Dl ++ outTpEv l n →
      InputIs G (Event.raw '' Dρ ∪ fixedEvents X n) ev)
    (h : DRel l t₀ τ (some xs, σ) d (outs ++ o)) (ht : t₀ ≤ now) (hτ : τ ≤ now)
    (g : Option (Ext.XState G.S.voc) × Trace G.S.voc.toSignature → Option (Option (Ext.XState G.S.voc) × Trace G.S.voc.toSignature))
    (hgn : ∀ σ, ¬ GoodS (g (none, σ)))
    (hg : GoodS ((mu1 (enforcer X Cau Sup) now Dρ (some xs, σ)).bind g)) :
    Ret (do
      let nowU ← u64Of now
      let rs ← rows I (Dl ++ outTpEv l d.output)
      let evs ← vecOf rs
      let e ← engine.Engine.react K I J d.engine G.prog funs nowU evs
      Result.ok ({ d with engine := e, output := d.output + 1 },
        o ++ [(⟨now, visible l (({x | x ∈ Dl} \ evSet G.cells e.suppressed.val) ∪ evSet G.cells e.caused.val)⟩ : OutTP)]))
      fun r => ∃ st', mu1 (enforcer X Cau Sup) now Dρ (some xs, σ) = some st' ∧ GoodS (g st') ∧
        DRel l now now st' r.1 (outs ++ r.2) ∧ r.1.now = d.now ∧ r.1.received = d.received ∧
        r.1.output = d.output + 1 := by
  obtain ⟨xs, hs, hst, hfl, L, hL, hout⟩ := h
  simp only [Option.some.injEq] at hs; subst hs
  have hlen : σ.len = d.output := (len_eq_flen hL).trans hfl
  refine (ret_u64Of now).bind fun nowU hnow => ?_
  refine (ret_rows hR _).bind fun rs hrs => ?_
  refine (ret_vecOf rs).bind fun evs hevs => ?_
  have hD := hIn d.output evs (by rw [hevs]; exact hrs)
  refine (react_spec K I J hR hf hG hX hst nowU (by omega) (by omega) hD).bind ?_
  rintro e ⟨s', C, N, hmu, hst', hC, hN⟩
  rw [hnow] at hmu hst'
  by_cases hin : REv.InDB C Cau ∧ REv.InDB N Sup
  · have hstep : mu1 (enforcer X Cau Sup) now Dρ (some xs, σ) =
        (σ.snoc? now ((Dρ \ REv.toDB N) ∪ REv.toDB C)).map fun σ' => (some s', σ') := by
      simp only [mu1, enforcer, hlen, hmu, dif_pos hin]
    rw [hstep] at hg
    obtain ⟨stE, hE, hEs⟩ := hg
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.1 hE
    obtain ⟨σ', hσ', rfl⟩ := Option.map_eq_some_iff.1 h1
    have hL' := snoc_seq hL hσ'
    refine ret_ok.2 ⟨(some s', σ'), by rw [hstep, hσ']; rfl, ⟨stE, h2, hEs⟩, ⟨s', rfl, hst', ?_, _, hL', ?_⟩, rfl, rfl, rfl⟩
    · show flen σ' = d.output + 1
      rw [flen_of_fin hL', List.length_append, ← flen_of_fin hL, hfl]; rfl
    · simp only [List.map_append, hout, List.map_cons, List.map_nil, List.append_assoc]
      rw [raw_diff_union, raw_toDB hin.1, raw_toDB hin.2, hDl, hC, hN]
  · exfalso
    have hstep : mu1 (enforcer X Cau Sup) now Dρ (some xs, σ) =
        (σ.snoc? now ((Dρ \ ∅) ∪ ∅)).map fun σ' => (none, σ') := by
      simp only [mu1, enforcer, hlen, hmu, dif_neg hin]
    rw [hstep] at hg
    obtain ⟨stE, hE, hEs⟩ := hg
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.1 hE
    obtain ⟨σ', -, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact hgn σ' ⟨stE, h2, hEs⟩

end

end EnfflashVerified
