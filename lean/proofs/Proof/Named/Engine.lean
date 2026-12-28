/-
  **Lemma 4 of `Enforces`** (`engine_ideal`): the engine as the named enforcer
  (`OnLoaded.enforcer`, `Spec/OnLoaded.lean`) never becomes `illegal`, its run is always defined,
  and while it has not stopped its trace is that of the ideal enforcer (`ideal`,
  `Proof/Named/Ideal.lean`): each `react` is one `μ` step of `X` and each `act` one `ν` step.
-/
import Proof.Named.Ideal
import Proof.AlgRun
import Proof.Basics

namespace EnfflashVerified.Gen.OnLoaded
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

/-! ### Algorithm 1 is defined on an infinite trace while its traces stay finite and ordered -/

section
variable {Sig : Signature} {Cau' Sup' : Set Sig.ℰ}

theorem tau_mono {ρ : Trace Sig} (hρ : ρ.length = ⊤) (k : ℕ) : ρ.τ k ≤ ρ.τ (k + 1) := by
  obtain ⟨f, hseq⟩ : ∃ f, ρ.seq = .inf f := by
    cases hs : ρ.seq with
    | fin l' => simp [Trace.length, hs, Seq.length] at hρ
    | inf f => exact ⟨f, rfl⟩
  have := ρ.mono k (f k) (f (k + 1)) (by simp [Seq.get?, hseq]) (by simp [Seq.get?, hseq])
  simp only [Trace.τ, hseq, Seq.get?, Option.map_some, Option.getD_some]
  exact this

theorem lastTs_snoc {σ σ' : Trace Sig} {L} (hL : σ.seq = .fin L) {τ : ℕ} {D : DB Sig}
    (h : σ.snoc? τ D = some σ') : (∃ L', σ'.seq = .fin L') ∧ σ'.lastTs? = some τ := by
  have := snoc_seq hL h
  refine ⟨⟨_, this⟩, ?_⟩
  unfold Trace.lastTs?; rw [this]; simp

theorem proLoop_last (E : Enforcer Sig Cau' Sup') : ∀ (m a : ℕ) (st st' : E.𝒮 × Trace Sig),
    proLoop E (List.range' a m) st = some st' → (∃ L, st.2.seq = .fin L) → (∀ τ' ∈ st.2.lastTs?, τ' ≤ a) →
    (∃ L, st'.2.seq = .fin L) ∧ ∀ τ' ∈ st'.2.lastTs?, τ' ≤ a + m
  | 0, a, st, st', h, hf, hl => by cases h; exact ⟨hf, by simpa using hl⟩
  | m + 1, a, ⟨s, σ⟩, st', h, ⟨L, hL⟩, hl => by
    rw [List.range'_succ] at h
    rcases hν : E.ν s σ.len a with ⟨s', _ | C⟩
    · simp only [proLoop, hν] at h
      have := proLoop_last E m (a + 1) (s', σ) st' h ⟨L, hL⟩ (fun τ' hτ' => (hl τ' hτ').trans (by omega))
      exact ⟨this.1, fun τ' hτ' => (this.2 τ' hτ').trans (by omega)⟩
    · simp only [proLoop, hν] at h
      obtain ⟨σ', h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hf', hl'⟩ := lastTs_snoc hL h1
      have := proLoop_last E m (a + 1) (s', σ') st' h2 hf' (fun τ' hτ' => by
        rw [hl'] at hτ'; cases hτ'; omega)
      exact ⟨this.1, fun τ' hτ' => (this.2 τ' hτ').trans (by omega)⟩

theorem run_last (E : Enforcer Sig Cau' Sup') {ρ : Trace Sig} (hρ : ρ.length = ⊤) :
    ∀ k st, runA E ρ k = some st → (∃ L, st.2.seq = .fin L) ∧ ∀ τ' ∈ st.2.lastTs?, τ' ≤ ρ.τ k
  | 0, st, h => by
    cases h
    exact ⟨⟨[], rfl⟩, by simp [Trace.lastTs?, Trace.empty]⟩
  | k + 1, st, h => by
    obtain ⟨⟨s0, σ0⟩, h0, h1⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨L, hL⟩, hl⟩ := run_last E hρ k _ h0
    rcases hμ : E.μ s0 σ0.len (ρ.τ k) (ρ.D k) with ⟨s', C, S⟩
    simp only [iter, hμ] at h1
    obtain ⟨σ', h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨hf', hl'⟩ := lastTs_snoc hL h2
    rw [proRange_inf hρ] at h3
    have := proLoop_last E _ _ _ st h3 hf' (fun τ' hτ' => by rw [hl'] at hτ'; cases hτ'; exact le_rfl)
    refine ⟨this.1, fun τ' hτ' => (this.2 τ' hτ').trans ?_⟩
    have := tau_mono hρ k; omega

/-- A database of a trace is finite. -/
theorem D_finite {ρ : Trace Sig} (hρ : ρ.length = ⊤) (k : ℕ) : (ρ.D k).Finite := by
  obtain ⟨f, hseq⟩ : ∃ f, ρ.seq = .inf f := by
    cases hs : ρ.seq with
    | fin l' => simp [Trace.length, hs, Seq.length] at hρ
    | inf f => exact ⟨f, rfl⟩
  have := ρ.finite k (f k) (by simp [Seq.get?, hseq])
  simp only [Trace.D, hseq, Seq.get?, Option.map_some, Option.getD_some]
  exact this

end

/-! ### Results that return -/

theorem value?_ok {α : Type} {m : Result α} {a : α} (h : m = .ok a) : value? m = some a := by
  have hex : ∃ a, m = .ok a := ⟨a, h⟩
  unfold value?; rw [dif_pos hex]
  congr 1
  have h2 := hex.choose_spec.symm.trans h
  exact Result.ok_injective h2

theorem value?_none {α : Type} {m : Result α} (h : ¬ ∃ a, m = .ok a) : value? m = none := by
  unfold value?; rw [dif_neg h]

theorem rowlike_host (H : Host V) : Rowlike H.row (fun v : (Row V) => v.val) where
  rows r := ⟨r.deref, rfl, deref_val r⟩
  inj a b h := alloc.vec.Vec.ext a b h
  make v := ⟨v, rfl, rfl⟩

/-! ### The events the engine gets -/

section
variable (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Efc.Sig) (l : Efc.Core.Loaded)

theorem number_iff (hnd : l.names.Nodup) (p : U32) (n : String) :
    EnfflashVerified.number l n = some p ↔ l.names[p.val]? = some n := by
  constructor
  · intro h
    unfold EnfflashVerified.number at h
    split at h
    · rename_i hm
      rw [(u32_some h).1]; exact List.getElem?_idxOf hm
    · cases h
  · intro h
    have hm : n ∈ l.names := List.mem_of_getElem? h
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h
    have hidx : l.names.idxOf n = p.val := by rw [← he]; exact hnd.idxOf_getElem _ hlt
    unfold EnfflashVerified.number; rw [if_pos hm, hidx, u32_val]

theorem mem_known (hnd : l.names.Nodup) (evs : List (Draft.Event (voc M E).toSignature)) (x : U32 × List V) :
    x ∈ (evs.filterMap fun ev => (EnfflashVerified.number l ev.e.1.1).map (·, ev.args)) ↔ ∃ ev ∈ evs, Is M E l ev x := by
  simp only [List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨ev, hev, p, hp, rfl⟩
    exact ⟨ev, hev, (number_iff l hnd p _).1 hp, rfl⟩
  · rintro ⟨ev, hev, hn, ha⟩
    exact ⟨ev, hev, x.1, (number_iff l hnd x.1 _).2 hn, by rw [ha]⟩

/-- The rows as the driver loop makes them (`rows`). -/
theorem mapM_rows : ∀ xs : List (U32 × List V),
    (xs.mapM fun x : U32 × List V => do let row ← vecOf x.2; .ok (x.1, row) : Result (List (U32 × (Row V)))) = EnfflashVerified.rows H.row xs
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, mapM_rows xs, EnfflashVerified.rows]
    refine (bind_assoc_eq (vecOf x.2) _ _).trans (congrArg (Bind.bind (vecOf x.2)) (funext fun v => ?_))
    exact (bind_tc_ok (x.1, v) _).trans (bind_tc_ok v fun r => do let rs ← EnfflashVerified.rows H.row xs; .ok ((x.1, r) :: rs)).symm

end

theorem len_snoc {Sig : Signature} {σ σ' : Trace Sig} {L} (hL : σ.seq = .fin L) {τ : ℕ} {D : DB Sig}
    (h : σ.snoc? τ D = some σ') : σ'.len = σ.len + 1 ∧ ∃ L', σ'.seq = .fin L' := by
  have h' := snoc_seq hL h
  refine ⟨?_, _, h'⟩
  rw [len_eq_flen h', len_eq_flen hL, flen_of_fin h', flen_of_fin hL, List.length_append]; rfl

theorem len_empty {Sig : Signature} : (Trace.empty : Trace Sig).len = 0 := by
  rw [len_eq_flen (L := []) rfl]; rfl

/-! ### The engine follows the ideal enforcer -/

section
variable (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Efc.Sig) (l : Efc.Core.Loaded)
  (ord : ℕ → DB (voc M E).toSignature → List (Draft.Event (voc M E).toSignature))
  {G : Setup (Row V) V} (hc : G.cells = fun r => r.val)
  (hf : Lawful H.calls H.funs G.S) (hG : Good G) {X : Ext.XProgram G.S.voc} (hX : ProgramIs G X)
  (Cau Sup : Set U32)
  (hCau : ∀ C, InDB (V := G.S.voc) ∅ Cau C → Legal M E l (Causable M E sg) C)
  (hSup : ∀ C, InDB (V := G.S.voc) ∅ Sup C → Legal M E l (Suppressable M E sg) C)
  (hin : ∀ (n : Ext.Place) (xs : List (U32 × List V)) (ev : alloc.vec.Vec (U32 × (Row V))),
      (∀ x ∈ xs, ∃ m p, l.names[x.1.val]? = some m ∧ sg.find? m = some (.pred p) ∧ p.arity = x.2.length) →
      ev.val.map (fun y => (y.1, y.2.val)) = xs ++ EnfflashVerified.outTpEv l n.2.1 → InputIs G ({x | x ∈ xs} ∪ fixedEvents X n) ev)
  (hnd : l.names.Nodup)
  (hord : ∀ n D, D.Finite → ∀ ev, ev ∈ ord n D ↔ ev ∈ D)

include H hin hnd in
theorem input_ret (n : Ext.Place) (evs : List (Draft.Event (voc M E).toSignature))
    (hevs : ∀ ev ∈ evs, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2) :
    Ret (input M E l n.2.1 evs) fun ev => InputIs G ({x | ∃ e ∈ evs, Is M E l e x} ∪ fixedEvents X n) ev := by
  unfold input
  simp only [mapM_rows H]
  refine (ret_rows (rowlike_host H) _).bind fun rs hrs => (ret_vecOf rs).mono fun v hv => ?_
  have h := hin n _ v ?_ (by rw [hv]; exact hrs)
  · have hs : {x | x ∈ evs.filterMap fun ev => (EnfflashVerified.number l ev.e.1.1).map (·, ev.args)} = {x | ∃ e ∈ evs, Is M E l e x} := by
      ext x; exact mem_known M E l hnd evs x
    rwa [hs] at h
  · intro x hx
    obtain ⟨ev, hev, hn, ha⟩ := (mem_known M E l hnd evs x).1 hx
    obtain ⟨p, hp, hpa⟩ := hevs ev hev
    refine ⟨_, p, hn, hp, ?_⟩
    rw [← ha, ev.arity]; exact hpa

theorem ideal_nu_none (σ : Trace (voc M E).toSignature) (t : ℕ) :
    (ideal M E sg l X Cau Sup).ν none σ.len t = (none, none) := rfl

theorem idealLoop_none : ∀ (ts : List ℕ) (σ : Trace (voc M E).toSignature),
    proLoop (ideal M E sg l X Cau Sup) ts (none, σ) = some (none, σ)
  | [], σ => rfl
  | t :: ts, σ => by
    simp only [proLoop, ideal_nu_none]; exact idealLoop_none ts σ

theorem ideal_not_goodS (ts : List ℕ) (σ : Trace (voc M E).toSignature) :
    ¬ GoodS (proLoop (ideal M E sg l X Cau Sup) ts (none, σ)) := by
  rintro ⟨st, h, hs⟩
  rw [idealLoop_none] at h; cases h; cases hs

theorem enLoop_stopped : ∀ (ts : List ℕ) (σ : Trace (voc M E).toSignature),
    proLoop (enforcer M E H sg l ord) ts (.stopped, σ) = some (.stopped, σ)
  | [], σ => rfl
  | t :: ts, σ => by
    have hν : (enforcer M E H sg l ord).ν .stopped σ.len t = (.stopped, none) := rfl
    simp only [proLoop, hν]; exact enLoop_stopped ts σ

include hc hf hG hX hCau hSup hin hnd hord in
/-- **One `react` is one `μ` step**, or the engine stops. -/
theorem mu_sim {t₀ τ now : ℕ} {e : engine.Engine V (Row V)} {xs : Ext.XState G.S.voc} {σ : Trace (voc M E).toSignature}
    {D : DB (voc M E).toSignature} (hD : D.Finite)
    (hDs : ∀ ev ∈ D, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2)
    (hst : StateIs G t₀ τ σ.len xs e) (ht : t₀ ≤ now) (hτ : τ ≤ now)
    (hg : ((ideal M E sg l X Cau Sup).μ (some xs) σ.len now D).1.isSome) :
    (enforcer M E H sg l ord).μ (.running G.prog e) σ.len now D =
        (.stopped, visible M E l _ ∅, visible M E l _ ∅) ∨
      ∃ e' s' C N, (enforcer M E H sg l ord).μ (.running G.prog e) σ.len now D =
          (.running G.prog e', visible M E l _ C, visible M E l _ N) ∧
        (ideal M E sg l X Cau Sup).μ (some xs) σ.len now D = (some s', visible M E l _ C, visible M E l _ N) ∧
        StateIs G now now (σ.len + 1) s' e' := by
  have hR : Rowlike H.row G.cells := hc ▸ rowlike_host H
  have hreact : Ret (react M E H l G.prog e σ.len now (ord σ.len D)) fun e' => ∃ s' C N,
      Ext.mu X xs σ.len now (numD M E l D ∪ fixedEvents X (false, σ.len, now)) = some (s', C, N) ∧
      StateIs G now now (σ.len + 1) s' e' ∧ evSet G.cells e'.caused.val = C ∧
      evSet G.cells e'.suppressed.val = N := by
    unfold react
    refine (ret_u64Of now).bind fun nowU hnow => ?_
    refine (input_ret M E H sg l hin hnd (false, σ.len, now) (ord σ.len D)
      (fun ev hev => hDs ev ((hord _ D hD ev).1 hev))).bind fun evs hevs => ?_
    have hset : {x | ∃ ev ∈ ord σ.len D, Is M E l ev x} = numD M E l D := by
      ext x
      simp only [numD, Set.mem_setOf_eq]
      constructor
      · rintro ⟨ev, h1, h2⟩; exact ⟨ev, (hord _ D hD ev).1 h1, h2⟩
      · rintro ⟨ev, h1, h2⟩; exact ⟨ev, (hord _ D hD ev).2 h1, h2⟩
    rw [hset] at hevs
    refine (react_spec H.key H.row H.calls hR hf hG hX hst nowU (by omega) (by omega) hevs).mono ?_
    rintro e' ⟨s', C, N, hmu, hst', hC, hN, -⟩
    rw [hnow] at hmu hst'
    exact ⟨s', C, N, hmu, hst', hC, hN⟩
  by_cases hex : ∃ a, react M E H l G.prog e σ.len now (ord σ.len D) = .ok a
  · obtain ⟨e', he'⟩ := hex
    obtain ⟨s', C, N, hmu, hst', hC, hN⟩ := hreact.eq_ok he'
    have hv := value?_ok he'
    rw [hc] at hC hN
    change events e'.caused.val = C at hC
    change events e'.suppressed.val = N at hN
    have hin2 : InDB ∅ Cau C ∧ InDB ∅ Sup N := by
      by_contra hno
      simp only [ideal, hmu, if_neg hno] at hg
      cases hg
    right
    refine ⟨e', s', C, N, ?_, ?_, hst'⟩
    · simp only [enforcer, hv, hC, hN]
      rw [if_pos ⟨hCau C hin2.1, hSup N hin2.2⟩]
    · simp only [ideal, hmu, if_pos hin2]
  · left
    simp only [enforcer, value?_none hex]

include hc hf hG hX hCau hin hnd in
/-- **One `act` is one `ν` step**, or the engine stops. -/
theorem nu_sim {t₀ τ t : ℕ} {e : engine.Engine V (Row V)} {xs : Ext.XState G.S.voc} {σ : Trace (voc M E).toSignature}
    (hst : StateIs G t₀ τ σ.len xs e) (ht : t₀ ≤ t) (hτ : τ ≤ t)
    (hg : ((ideal M E sg l X Cau Sup).ν (some xs) σ.len t).1.isSome) :
    (enforcer M E H sg l ord).ν (.running G.prog e) σ.len t = (.stopped, none) ∨
    (∃ e' τ₁, τ₁ ≤ t ∧ (enforcer M E H sg l ord).ν (.running G.prog e) σ.len t = (.running G.prog e', none) ∧
      (ideal M E sg l X Cau Sup).ν (some xs) σ.len t = (some xs, none) ∧ StateIs G (t + 1) τ₁ σ.len xs e') ∨
    (∃ e' s' C, (enforcer M E H sg l ord).ν (.running G.prog e) σ.len t = (.running G.prog e', some (visible M E l _ C)) ∧
      (ideal M E sg l X Cau Sup).ν (some xs) σ.len t = (some s', some (visible M E l _ C)) ∧
      StateIs G (t + 1) t (σ.len + 1) s' e') := by
  have hR : Rowlike H.row G.cells := hc ▸ rowlike_host H
  have hact : Ret (act M E H l G.prog e σ.len t) fun y =>
      (y.1 = false ∧ Ext.nu X xs σ.len t (fixedEvents X (true, σ.len, t)) = some (xs, none) ∧
        ∃ τ' ≤ t, StateIs G (t + 1) τ' σ.len xs y.2) ∨
      (y.1 = true ∧ ∃ s' C N, Ext.nu X xs σ.len t (fixedEvents X (true, σ.len, t)) = some (s', some (C, N)) ∧
        StateIs G (t + 1) t (σ.len + 1) s' y.2 ∧ evSet G.cells y.2.caused.val = C) := by
    unfold act
    refine (ret_u64Of t).bind fun nowU hnow => ?_
    refine (input_ret M E H sg l hin hnd (true, σ.len, t) [] (by simp)).bind fun evs hevs => ?_
    have he : {x | ∃ e ∈ ([] : List (Draft.Event (voc M E).toSignature)), Is M E l e x} = (∅ : Set (U32 × List V)) := by
      ext; simp
    rw [he, Set.empty_union] at hevs
    refine (act_spec H.key H.row H.calls hR hf hG hX hst nowU (by omega) (by omega) hevs).mono ?_
    rintro ⟨b, e'⟩ (⟨hb, hnu, τ', hτ', hst'⟩ | ⟨hb, s', C, N, hnu, hst', hC, -⟩)
    · rw [hnow] at hnu hτ' hst'
      exact .inl ⟨hb, hnu, τ', hτ', hst'⟩
    · rw [hnow] at hnu hst'
      exact .inr ⟨hb, s', C, N, hnu, hst', hC⟩
  by_cases hex : ∃ a, act M E H l G.prog e σ.len t = .ok a
  · obtain ⟨⟨b, e'⟩, he'⟩ := hex
    have hv := value?_ok he'
    rcases hact.eq_ok he' with ⟨hb, hnu, τ', hτ', hst'⟩ | ⟨hb, s', C, N, hnu, hst', hC⟩
    · simp only at hb; subst hb
      right; left
      refine ⟨e', τ', hτ', ?_, ?_, hst'⟩
      · simp only [enforcer, hv]
      · simp only [ideal, hnu]
    · simp only at hb hst' hC; subst hb
      rw [hc] at hC
      change events _ = C at hC
      have hin2 : InDB ∅ Cau C := by
        by_contra hno
        simp only [ideal, hnu, if_neg hno] at hg
        cases hg
      right; right
      refine ⟨e', s', C, ?_, ?_, hst'⟩
      · simp only [enforcer, hv, hC]
        rw [if_pos (hCau C hin2)]
      · simp only [ideal, hnu, if_pos hin2]
  · left
    simp only [enforcer, value?_none hex]

theorem snoc_fin {Sig : Signature} {σ σ' : Trace Sig} {τ : ℕ} {D : DB Sig} (h : σ.snoc? τ D = some σ') :
    ∃ L, σ.seq = .fin L := by
  rw [Trace.snoc?_eq] at h
  split at h
  · rename_i hc; exact hc.1
  · cases h

theorem snoc_ok {Sig : Signature} {σ : Trace Sig} {τ : ℕ} {D : DB Sig} (h1 : ∃ L, σ.seq = .fin L)
    (h2 : D.Finite) (h3 : ∀ τ' ∈ σ.lastTs?, τ' ≤ τ) : ∃ σ', σ.snoc? τ D = some σ' := by
  rw [Trace.snoc?_eq, dif_pos ⟨h1, h2, h3⟩]; exact ⟨_, rfl⟩

theorem run_succ' {Sig : Signature} {Cau' Sup' : Set Sig.ℰ} (E' : Enforcer Sig Cau' Sup') {ρ : Trace Sig} {k : ℕ}
    {st} (h : runA E' ρ k = some st) : runA E' ρ (k + 1) = iter E' ρ k st := by
  show (runA E' ρ k).bind _ = _; rw [h]; rfl

theorem good_cons {ts : List ℕ} {s} {σ : Trace (voc M E).toSignature} {t : ℕ}
    (hg : GoodS (proLoop (ideal M E sg l X Cau Sup) (t :: ts) (s, σ))) :
    ((ideal M E sg l X Cau Sup).ν s σ.len t).1.isSome := by
  rcases hν : (ideal M E sg l X Cau Sup).ν s σ.len t with ⟨_ | s1, _ | C⟩
  · simp only [proLoop, hν] at hg; exact absurd hg (ideal_not_goodS M E sg l Cau Sup _ _)
  · simp only [proLoop, hν] at hg
    rcases hs : σ.snoc? t C.1 with _ | σ'
    · obtain ⟨_, h, _⟩ := hg; rw [hs] at h; cases h
    · rw [hs] at hg; exact absurd hg (ideal_not_goodS M E sg l Cau Sup _ _)
  · rfl
  · rfl

include hc hf hG hX hCau hin hnd in
theorem loop_sim : ∀ (m a : ℕ) (e : engine.Engine V (Row V)) (xs : Ext.XState G.S.voc) (σ : Trace (voc M E).toSignature)
    (t₀ τ : ℕ), StateIs G t₀ τ σ.len xs e → t₀ ≤ a → τ ≤ a →
    GoodS (proLoop (ideal M E sg l X Cau Sup) (List.range' a m) (some xs, σ)) →
    ∃ s σ', proLoop (enforcer M E H sg l ord) (List.range' a m) (.running G.prog e, σ) = some (s, σ') ∧
      (s = .stopped ∨ ∃ e' xs' t₀' τ', s = .running G.prog e' ∧
        proLoop (ideal M E sg l X Cau Sup) (List.range' a m) (some xs, σ) = some (some xs', σ') ∧
        StateIs G t₀' τ' σ'.len xs' e' ∧ t₀' ≤ a + m ∧ τ' ≤ a + m)
  | 0, a, e, xs, σ, t₀, τ, hst, ht, hτ, _ =>
    ⟨_, _, rfl, .inr ⟨e, xs, t₀, τ, rfl, rfl, hst, by omega, by omega⟩⟩
  | m + 1, a, e, xs, σ, t₀, τ, hst, ht, hτ, hg => by
    rw [List.range'_succ] at hg ⊢
    have hg1 := good_cons M E sg l Cau Sup hg
    rcases nu_sim M E H sg l ord hc hf hG hX Cau Sup hCau hin hnd hst ht hτ hg1 with
      hstop | ⟨e', τ₁, hτ₁, hen, hid, hst'⟩ | ⟨e', s', C, hen, hid, hst'⟩
    · refine ⟨.stopped, σ, ?_, .inl rfl⟩
      simp only [proLoop, hstop]; exact enLoop_stopped M E H sg l ord _ σ
    · simp only [proLoop, hid] at hg
      obtain ⟨s2, σ2, h1, h2⟩ := loop_sim m (a + 1) e' xs σ (a + 1) τ₁ hst' le_rfl (by omega) hg
      refine ⟨s2, σ2, ?_, ?_⟩
      · simp only [proLoop, hen]; exact h1
      · rcases h2 with h2 | ⟨e2, xs2, t2, τ2, h2a, h2b, h2c, h2d, h2e⟩
        · exact .inl h2
        · refine .inr ⟨e2, xs2, t2, τ2, h2a, ?_, h2c, by omega, by omega⟩
          simp only [proLoop, hid]; exact h2b
    · simp only [proLoop, hid] at hg
      rcases hs : σ.snoc? a (visible M E l _ C).1 with _ | σ1
      · obtain ⟨_, h, _⟩ := hg; rw [hs] at h; cases h
      · rw [hs] at hg
        obtain ⟨L, hL⟩ := snoc_fin hs
        rw [← (len_snoc hL hs).1] at hst'
        obtain ⟨s2, σ2, h1, h2⟩ := loop_sim m (a + 1) e' s' σ1 (a + 1) a hst' le_rfl (by omega) hg
        refine ⟨s2, σ2, ?_, ?_⟩
        · simp only [proLoop, hen]; rw [hs]; exact h1
        · rcases h2 with h2 | ⟨e2, xs2, t2, τ2, h2a, h2b, h2c, h2d, h2e⟩
          · exact .inl h2
          · refine .inr ⟨e2, xs2, t2, τ2, h2a, ?_, h2c, by omega, by omega⟩
            simp only [proLoop, hid]; rw [hs]; exact h2b

theorem iter_stop {ρ : Trace (voc M E).toSignature} (hρ : ρ.length = ⊤) {k : ℕ} {s : State V} {σ : Trace (voc M E).toSignature}
    (hμ : (enforcer M E H sg l ord).μ s σ.len (ρ.τ k) (ρ.D k) = (.stopped, visible M E l _ ∅, visible M E l _ ∅))
    (h1 : ∃ L, σ.seq = .fin L) (h3 : ∀ τ' ∈ σ.lastTs?, τ' ≤ ρ.τ k) :
    ∃ σ', iter (enforcer M E H sg l ord) ρ k (s, σ) = some (.stopped, σ') := by
  have hfin : ((ρ.D k \ (visible M E l (Suppressable M E sg) ∅).1) ∪ (visible M E l (Causable M E sg) ∅).1).Finite :=
    ((D_finite hρ k).subset Set.diff_subset).union
      (Set.finite_empty.subset (by rintro ev ⟨_, _, x, hx, _⟩; exact hx))
  obtain ⟨σ', hs⟩ := snoc_ok h1 hfin h3
  refine ⟨σ', ?_⟩
  simp only [iter, hμ]; rw [hs]; exact enLoop_stopped M E H sg l ord _ σ'

include hc hf hG hX hCau hSup hin hnd hord in
theorem sim_run (hnew : Ret (create H l) fun r => r.1 = G.prog ∧ StateIs G 0 0 0 ⟨fun _ => ∅, ∅⟩ r.2)
    {ρ : Trace (voc M E).toSignature} (hρ : ρ.length = ⊤)
    (hsig : ∀ i, ∀ ev ∈ ρ.D i, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2)
    (hrun : ∀ k, ∃ xs σ, runA (ideal M E sg l X Cau Sup) ρ k = some (some xs, σ)) :
    ∀ k, ∃ s σ, runA (enforcer M E H sg l ord) ρ k = some (s, σ) ∧
      (s = .stopped ∨ ∃ e xs t₀ τ, s = .running G.prog e ∧
        runA (ideal M E sg l X Cau Sup) ρ k = some (some xs, σ) ∧
        StateIs G t₀ τ σ.len xs e ∧ t₀ ≤ ρ.τ k ∧ τ ≤ ρ.τ k)
  | 0 => by
    refine ⟨_, _, rfl, ?_⟩
    by_cases hex : ∃ a, create H l = .ok a
    · obtain ⟨⟨prog, e⟩, he⟩ := hex
      obtain ⟨hp, hst⟩ := hnew.eq_ok he
      simp only at hp hst
      refine .inr ⟨e, ⟨fun _ => ∅, ∅⟩, 0, 0, ?_, rfl, by rw [len_empty]; exact hst, Nat.zero_le _, Nat.zero_le _⟩
      simp only [enforcer, value?_ok he, hp]
    · left; simp only [enforcer, value?_none hex]
  | k + 1 => by
    obtain ⟨s, σ, hk, hs⟩ := sim_run hnew hρ hsig hrun k
    obtain ⟨hfin, hlast⟩ := run_last _ hρ k _ hk
    rcases hs with rfl | ⟨e, xs, t₀, τ, rfl, hid, hst, ht₀, hτ⟩
    · obtain ⟨σ', h⟩ := iter_stop M E H sg l ord hρ (s := .stopped) (σ := σ) rfl hfin hlast
      exact ⟨_, _, (run_succ' _ hk).trans h, .inl rfl⟩
    · obtain ⟨xs1, σi, hidk1⟩ := hrun (k + 1)
      rw [run_succ' _ hid] at hidk1
      have hg : ((ideal M E sg l X Cau Sup).μ (some xs) σ.len (ρ.τ k) (ρ.D k)).1.isSome := by
        rcases hμi : (ideal M E sg l X Cau Sup).μ (some xs) σ.len (ρ.τ k) (ρ.D k) with ⟨s1, C, S⟩
        simp only [iter, hμi] at hidk1
        cases s1 with
        | none =>
          exfalso
          obtain ⟨σ1, -, hloop⟩ := Option.bind_eq_some_iff.1 hidk1
          rw [idealLoop_none] at hloop
          cases hloop
        | some _ => rfl
      rcases mu_sim M E H sg l ord hc hf hG hX Cau Sup hCau hSup hin hnd hord (D_finite hρ k) (hsig k)
          hst ht₀ hτ hg with hstop | ⟨e', s', C, N, hen, hid', hst'⟩
      · obtain ⟨σ', h⟩ := iter_stop M E H sg l ord hρ hstop hfin hlast
        exact ⟨_, _, (run_succ' _ hk).trans h, .inl rfl⟩
      · simp only [iter, hid'] at hidk1
        obtain ⟨σ1, hsn, hloop⟩ := Option.bind_eq_some_iff.1 hidk1
        obtain ⟨L, hL⟩ := snoc_fin hsn
        rw [← (len_snoc hL hsn).1] at hst'
        rw [proRange_inf hρ] at hloop
        obtain ⟨s2, σ2, h1, h2⟩ := loop_sim M E H sg l ord hc hf hG hX Cau Sup hCau hin hnd _ _ e' s' σ1
          (ρ.τ k) (ρ.τ k) hst' le_rfl le_rfl ⟨_, hloop, rfl⟩
        have hmono := tau_mono hρ k
        refine ⟨s2, σ2, ?_, ?_⟩
        · rw [run_succ' _ hk]; simp only [iter, hen]; rw [hsn, proRange_inf hρ]; exact h1
        · rcases h2 with h2 | ⟨e2, xs2, t2, τ2, h2a, h2b, h2c, h2d, h2e⟩
          · exact .inl h2
          · refine .inr ⟨e2, xs2, t2, τ2, h2a, ?_, h2c, by omega, by omega⟩
            rw [run_succ' _ hid]; simp only [iter, hid']; rw [hsn, proRange_inf hρ]; exact h2b

include hc hf hG hX hCau hSup hin hnd hord in
/-- **Lemma 4.** -/
theorem engine_ideal (hnew : Ret (create H l) fun r => r.1 = G.prog ∧ StateIs G 0 0 0 ⟨fun _ => ∅, ∅⟩ r.2)
    (_hlen : l.names.length < 2 ^ 32)
    {ρ : Trace (voc M E).toSignature} (hρ : ρ.length = ⊤)
    (hsig : ∀ i, ∀ ev ∈ ρ.D i, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2)
    (hrun : ∀ k, ∃ xs σ, runA (ideal M E sg l X Cau Sup) ρ k = some (some xs, σ)) (k : ℕ) :
    ∃ s σ, runA (enforcer M E H sg l ord) ρ k = some (s, σ) ∧ s ≠ .illegal ∧
      (s ≠ .stopped → ∃ xs, runA (ideal M E sg l X Cau Sup) ρ k = some (some xs, σ)) := by
  obtain ⟨s, σ, h, hs⟩ := sim_run M E H sg l ord hc hf hG hX Cau Sup hCau hSup hin hnd hord hnew hρ hsig hrun k
  refine ⟨s, σ, h, ?_, ?_⟩
  · rcases hs with rfl | ⟨e, -, -, -, rfl, -⟩ <;> nofun
  · intro hne
    rcases hs with rfl | ⟨e, xs, -, -, -, hid, -⟩
    · exact absurd rfl hne
    · exact ⟨xs, hid⟩

end

end EnfflashVerified.Gen.OnLoaded
