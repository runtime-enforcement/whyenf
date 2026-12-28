/-
  **The ideal enforcer for a log** (`ideal`), and its output (`ideal_out`). As `Proof/Named/Ideal.lean` and
  `Proof/Named/IdealOut.lean`, but the program gets the events `inN j` for the `j`-th time-point of the input, which
  need not have all of its events: the tool leaves out `tp(n)` and `ts(t)` if the program does not read them (`rd`).
-/
import Proof.Named.IdealOut

namespace EnfflashVerified.Gen.OnLoaded.Loop
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

/-- Algorithm 1 with the `μ` and `ν` of `X`, which gets the events `inN j` for the `j`-th time-point of the input
    (`none`: `X` fails, or has an effect on other events). The state has the number of time-points of the input. -/
noncomputable def ideal (M : Meaning V) (E : Finset (String × ℕ)) (sg : Efc.Sig) (l : Efc.Core.Loaded) {S : Sem V}
    (inN : ℕ → Set (U32 × List V)) (X : Ext.XProgram S.voc) (Cau Sup : Set U32) :
    Enforcer (voc M E).toSignature (Causable M E sg) (Suppressable M E sg) where
  𝒮 := Option (Ext.XState S.voc × ℕ)
  s₀ := some (⟨fun _ => ∅, ∅⟩, 0)
  μ s n τ _ :=
    match s with
    | none => (none, visible M E l _ ∅, visible M E l _ ∅)
    | some (st, j) =>
      match Ext.mu X st n τ (inN j ∪ fixedEvents X (false, n, τ)) with
      | some (st', C, N) =>
        if InDB ∅ Cau C ∧ InDB ∅ Sup N then (some (st', j + 1), visible M E l _ C, visible M E l _ N)
        else (none, visible M E l _ ∅, visible M E l _ ∅)
      | none => (none, visible M E l _ ∅, visible M E l _ ∅)
  ν s n τ :=
    match s with
    | none => (none, none)
    | some (st, j) =>
      match Ext.nu X st n τ (fixedEvents X (true, n, τ)) with
      | some (st', none) => (some (st', j), none)
      | some (st', some (C, _)) => if InDB ∅ Cau C then (some (st', j), some (visible M E l _ C)) else (none, none)
      | none => (none, none)

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {sg : Efc.Sig} {l : Efc.Core.Loaded} {S : Sem V} {rd : String → Prop}

/-- The databases have the same events with a number that are not hidden, for the names with `rd`. -/
def DR (rd : String → Prop) (l : Efc.Core.Loaded) (D : DB (voc M E).toSignature) (D' : DB S.voc.toSignature) : Prop :=
  ∀ n p args, l.names[p.val]? = some n → hidden n = false → rd n →
    ((∃ ev ∈ D, ev.e.1.1 = n ∧ ev.args = args) ↔ ∃ ev ∈ D', ev.e = p ∧ ev.args = args)

/-- `ρN` is the input `inN`, which has the events of `ρ` with a name that is read. -/
def IsNum (rd : String → Prop) (l : Efc.Core.Loaded) (inN : ℕ → Set (U32 × List V)) (ρ : Trace (voc M E).toSignature)
    (ρN : Trace S.voc.toSignature) : Prop :=
  ρN.length = ⊤ ∧ ρN.τ = ρ.τ ∧ (∀ i, raw '' ρN.D i = inN i) ∧ ∀ i, DR (S := S) rd l (ρ.D i) (ρN.D i)

variable {A : Set (voc M E).ℰ} {C : Set (U32 × List V)}

theorem dr_visible (hnd : l.names.Nodup) (hL : Legal M E l A C) {F : Set U32} (hin : InDB (V := S.voc) ∅ F C) :
    DR (S := S) rd l (visible M E l A C).1 (toDB C) := by
  intro n p args hp hh hrd
  constructor
  · rintro ⟨ev, hev, hn, rfl⟩
    have hx := (mem_visible hnd hL hp hh hn).1 hev
    exact ⟨⟨p, ev.args, (hin _ hx (Set.notMem_empty _)).2⟩, hx, rfl, rfl⟩
  · rintro ⟨ev, hev, rfl, rfl⟩
    exact visible_of hL hp hh hev

/-- One time-point of `μ`. -/
theorem dr_mu (hnd : l.names.Nodup) {A' : Set (voc M E).ℰ} {N : Set (U32 × List V)} (hC : Legal M E l A C)
    (hN : Legal M E l A' N) {F F' : Set U32} (hinC : InDB (V := S.voc) ∅ F C) (hinN : InDB (V := S.voc) ∅ F' N)
    {D : DB (voc M E).toSignature} {D' : DB S.voc.toSignature} (h : DR (S := S) rd l D D') :
    DR (S := S) rd l ((D \ (visible M E l A' N).1) ∪ (visible M E l A C).1) ((D' \ toDB N) ∪ toDB C) := by
  intro n p args hp hh hrd
  have h1 := dr_visible (rd := rd) hnd hC hinC n p args hp hh hrd
  have h2 := h n p args hp hh hrd
  constructor
  · rintro ⟨ev, ⟨hev, hnot⟩ | hev, hn, ha⟩
    · obtain ⟨ev', hev', he, ha'⟩ := h2.1 ⟨ev, hev, hn, ha⟩
      refine ⟨ev', .inl ⟨hev', fun hh' => hnot ?_⟩, he, ha'⟩
      rw [mem_visible hnd hN hp hh hn, ha, ← ha', ← he]; exact hh'
    · obtain ⟨ev', hev', h⟩ := h1.1 ⟨ev, hev, hn, ha⟩; exact ⟨ev', .inr hev', h⟩
  · rintro ⟨ev', ⟨hev', hnot⟩ | hev', he, ha'⟩
    · obtain ⟨ev, hev, hn, ha⟩ := h2.2 ⟨ev', hev', he, ha'⟩
      refine ⟨ev, .inl ⟨hev, fun hh' => hnot ?_⟩, hn, ha⟩
      rw [mem_visible hnd hN hp hh hn, ha, ← ha', ← he] at hh'; exact hh'
    · obtain ⟨ev, hev, h⟩ := h1.2 ⟨ev', hev', he, ha'⟩; exact ⟨ev, .inr hev, h⟩

/-! ### Traces -/

/-- The finite traces have the same times and events (`DR`), and the first one satisfies `P`. -/
def TR (rd : String → Prop) (l : Efc.Core.Loaded) (P : Draft.Event (voc M E).toSignature → Prop) (σ : Trace (voc M E).toSignature)
    (σN : Trace S.voc.toSignature) : Prop :=
  ∃ L LN, σ.seq = .fin L ∧ σN.seq = .fin LN ∧ L.length = LN.length ∧
    ∀ (i : ℕ) (a : ℕ × DB (voc M E).toSignature) (b : ℕ × DB S.voc.toSignature), L[i]? = some a → LN[i]? = some b → a.1 = b.1 ∧ DR (S := S) rd l a.2 b.2 ∧ ∀ ev ∈ a.2, P ev

variable {P : Draft.Event (voc M E).toSignature → Prop}

theorem TR.len {σ : Trace (voc M E).toSignature} {σN : Trace S.voc.toSignature} (h : TR (S := S) rd l P σ σN) :
    σ.len = σN.len := by
  obtain ⟨L, LN, h1, h2, h3, -⟩ := h
  rw [len_eq_flen h1, len_eq_flen h2, flen_of_fin h1, flen_of_fin h2, h3]

theorem TR.snoc {σ : Trace (voc M E).toSignature} {σN σN' : Trace S.voc.toSignature} (h : TR (S := S) rd l P σ σN)
    {t : ℕ} {D : DB (voc M E).toSignature} {D' : DB S.voc.toSignature} (hs : σN.snoc? t D' = some σN')
    (hf : D.Finite) (hD : DR (S := S) rd l D D') (hP : ∀ ev ∈ D, P ev) :
    ∃ σ', σ.snoc? t D = some σ' ∧ TR (S := S) rd l P σ' σN' := by
  obtain ⟨L, LN, h1, h2, h3, h4⟩ := h
  obtain ⟨-, -, hlast⟩ := canSnoc_of hs
  have hc : σ.CanSnoc t D := by
    refine ⟨⟨L, h1⟩, hf, fun t' ht' => hlast t' ?_⟩
    simp only [Trace.lastTs?, h1, h2, Option.mem_def, Option.map_eq_some_iff, List.getLast?_eq_getElem?] at ht' ⊢
    obtain ⟨a, ha, rfl⟩ := ht'
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    refine ⟨LN[L.length - 1], ?_, ?_⟩
    · rw [show LN.length - 1 = L.length - 1 by rw [h3]]; exact List.getElem?_eq_getElem _
    · exact (h4 _ _ _ ha (List.getElem?_eq_getElem (by omega))).1.symm
  have hs' : σ.snoc? t D = some (σ.snoc t D hc) := by rw [Trace.snoc?_eq]; exact dif_pos hc
  refine ⟨_, hs', L ++ [(t, D)], LN ++ [(t, D')], snoc_seq h1 hs', snoc_seq h2 hs, by simp [h3], fun i a b ha hb => ?_⟩
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at ha
    rw [List.getElem?_append_left (by omega)] at hb
    exact h4 i a b ha hb
  · have hi' : i < L.length + 1 := by have := (List.getElem?_eq_some_iff.1 ha).1; simpa using this
    have hi : i = L.length := by omega
    subst hi
    rw [List.getElem?_append_right le_rfl] at ha
    rw [h3, List.getElem?_append_right le_rfl] at hb
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ha hb
    subst ha hb; exact ⟨rfl, hD, hP⟩

/-! ### Algorithm 1 -/

section
variable {inN : ℕ → Set (U32 × List V)} (X : Ext.XProgram S.voc) (Cau Sup : Set U32)
  (hCau : ∀ C, InDB (V := S.voc) ∅ Cau C → Legal M E l (Causable M E sg) C)
  (hSup : ∀ C, InDB (V := S.voc) ∅ Sup C → Legal M E l (Suppressable M E sg) C) (hnd : l.names.Nodup)
  (hP : ∀ C, InDB (V := S.voc) ∅ Cau C → ∀ ev ∈ (visible M E l (Causable M E sg) C).1, P ev)
include hCau hnd hP

theorem proLoop_ideal (j : ℕ) : ∀ (ts : List ℕ) (xs : Ext.XState S.voc) (σ : Trace (voc M E).toSignature) (σN : Trace S.voc.toSignature) stN,
    TR (S := S) rd l P σ σN → proLoop (EnfflashVerified.enforcer X Cau Sup) ts (some xs, σN) = some stN → stN.1.isSome →
    ∃ σ', proLoop (ideal M E sg l inN X Cau Sup) ts (some (xs, j), σ) = some (stN.1.map (·, j), σ') ∧ TR (S := S) rd l P σ' stN.2
  | [], xs, σ, σN, stN, h, hr, _ => by cases hr; exact ⟨σ, rfl, h⟩
  | t :: ts, xs, σ, σN, stN, h, hr, hs => by
    have hlen := h.len
    cases hnu : Ext.nu X xs σN.len t (fixedEvents X (true, σN.len, t)) with
    | none =>
      simp only [proLoop, EnfflashVerified.enforcer, hnu] at hr
      rw [num_none X Cau Sup ts σN stN hr] at hs; cases hs
    | some r =>
      obtain ⟨xs', o⟩ := r
      cases o with
      | none =>
        simp only [proLoop, EnfflashVerified.enforcer, hnu] at hr
        obtain ⟨σ', h1, h2⟩ := proLoop_ideal j ts xs' σ σN stN h hr hs
        refine ⟨σ', ?_, h2⟩
        simp only [proLoop, ideal, hlen, hnu]; exact h1
      | some CN =>
        obtain ⟨C, N⟩ := CN
        by_cases hin : InDB (V := S.voc) ∅ Cau C
        · simp only [proLoop, EnfflashVerified.enforcer, hnu, dif_pos hin] at hr
          obtain ⟨σN1, hs1, hr⟩ := Option.bind_eq_some_iff.1 hr
          rw [shown_empty] at hs1
          have hfin := (canSnoc_of hs1).2.1
          obtain ⟨σ1, h1, h2⟩ := h.snoc hs1 (visible_finite (M := M) (E := E) (l := l) (A := Causable M E sg) (finite_of_toDB hin hfin))
            (dr_visible hnd (hCau C hin) hin) (hP C hin)
          obtain ⟨σ', h3, h4⟩ := proLoop_ideal j ts xs' σ1 σN1 stN h2 hr hs
          refine ⟨σ', ?_, h4⟩
          simp only [proLoop, ideal, hlen, hnu, if_pos hin]
          rw [h1]; exact h3
        · simp only [proLoop, EnfflashVerified.enforcer, hnu, dif_neg hin] at hr
          rw [num_none X Cau Sup ts σN stN hr] at hs; cases hs

include hSup

theorem iter_ideal {ρ : Trace (voc M E).toSignature} {ρN : Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hN : IsNum rd l inN ρ ρN) (hPρ : ∀ i, ∀ ev ∈ ρ.D i, P ev) (i : ℕ) (xs : Ext.XState S.voc) (σ : Trace (voc M E).toSignature)
    (σN : Trace S.voc.toSignature) stN (h : TR (S := S) rd l P σ σN)
    (hr : iter (EnfflashVerified.enforcer X Cau Sup) ρN i (some xs, σN) = some stN) (hs : stN.1.isSome) :
    ∃ σ', iter (ideal M E sg l inN X Cau Sup) ρ i (some (xs, i), σ) = some (stN.1.map (·, i + 1), σ') ∧
      TR (S := S) rd l P σ' stN.2 := by
  have hlen := h.len
  obtain ⟨hNl, hNτ, hNi, hND⟩ := hN
  have hτ : ρN.τ i = ρ.τ i := congrFun hNτ i
  have hrg : proRange ρN i = proRange ρ i := by unfold proRange; rw [hρ, hNl, hNτ]
  rw [iter_eq] at hr ⊢
  rw [hrg, hτ] at hr
  obtain ⟨st1, hm, hr⟩ := Option.bind_eq_some_iff.1 hr
  cases hmu : Ext.mu X xs σN.len (ρ.τ i) ((fun ev => (ev.e, ev.args)) '' ρN.D i ∪ fixedEvents X (false, σN.len, (ρ.τ i))) with
  | none =>
    simp only [mu1, EnfflashVerified.enforcer, hmu] at hm
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hm
    rw [num_none X Cau Sup _ _ stN hr] at hs; cases hs
  | some r =>
    obtain ⟨xs', C, N⟩ := r
    by_cases hin : InDB (V := S.voc) ∅ Cau C ∧ InDB (V := S.voc) ∅ Sup N
    · simp only [mu1, EnfflashVerified.enforcer, hmu, dif_pos hin] at hm
      obtain ⟨σN1, hs1, rfl⟩ := Option.map_eq_some_iff.1 hm
      rw [shown_empty, shown_empty] at hs1
      have hfin := (canSnoc_of hs1).2.1
      have hfC : C.Finite := finite_of_toDB hin.1 (hfin.subset Set.subset_union_right)
      have hfρ : (ρ.D i).Finite := by
        unfold Trace.D
        cases hg : ρ.seq.get? i with
        | none => exact Set.finite_empty
        | some p => exact ρ.finite i p hg
      obtain ⟨σ1, h1, h2⟩ := h.snoc (D := (ρ.D i \ (visible M E l (Suppressable M E sg) N).1) ∪ (visible M E l (Causable M E sg) C).1) hs1
        ((hfρ.subset Set.sdiff_subset).union (visible_finite hfC))
        (dr_mu hnd (hCau C hin.1) (hSup N hin.2) hin.1 hin.2 (hND i))
        (fun ev hev => hev.elim (fun h => hPρ i ev h.1) fun h => hP C hin.1 ev h)
      obtain ⟨σ', h3, h4⟩ := proLoop_ideal (inN := inN) X Cau Sup hCau hnd hP (i + 1) _ xs' σ1 σN1 stN h2 hr hs
      refine ⟨σ', ?_, h4⟩
      have hm' : mu1 (ideal M E sg l inN X Cau Sup) (ρ.τ i) (ρ.D i) (some (xs, i), σ) = some (some (xs', i + 1), σ1) := by
        rw [show (fun ev : Draft.Event S.voc.toSignature => (ev.e, ev.args)) '' ρN.D i = _ from hNi i] at hmu
        simp only [mu1, ideal, hlen, hmu, if_pos hin]
        rw [h1]; rfl
      rw [hm']; exact h3
    · simp only [mu1, EnfflashVerified.enforcer, hmu, dif_neg hin] at hm
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hm
      rw [num_none X Cau Sup _ _ stN hr] at hs; cases hs

theorem run_ideal {ρ : Trace (voc M E).toSignature} {ρN : Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hN : IsNum rd l inN ρ ρN) (hPρ : ∀ i, ∀ ev ∈ ρ.D i, P ev)
    (hrun : ∀ k st, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some st → st.1.isSome) :
    ∀ k stN, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some stN →
      ∃ σ, runA (ideal M E sg l inN X Cau Sup) ρ k = some (stN.1.map (·, k), σ) ∧ TR (S := S) rd l P σ stN.2
  | 0, stN, h => by
    cases h
    exact ⟨Trace.empty, rfl, [], [], rfl, rfl, rfl, fun i a b ha => by simp at ha⟩
  | k + 1, stN, h => by
    have hs := hrun _ _ h
    obtain ⟨⟨s, σN⟩, h0, h1⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨σ, h2, h3⟩ := run_ideal hρ hN hPρ hrun k _ h0
    obtain ⟨xs, rfl⟩ := Option.isSome_iff_exists.1 (hrun _ _ h0)
    obtain ⟨σ', h4, h5⟩ := iter_ideal (inN := inN) X Cau Sup hCau hSup hnd hP hρ hN hPρ k xs σ σN stN h3 h1 hs
    exact ⟨σ', by rw [runA, h2]; exact h4, h5⟩

end

/-- If the enforcer by numbers runs, so does the ideal one. -/
theorem run_some {inN : ℕ → Set (U32 × List V)} (X : Ext.XProgram S.voc) (Cau Sup : Set U32)
    (hCau : ∀ C, InDB (V := S.voc) ∅ Cau C → Legal M E l (Causable M E sg) C)
    (hSup : ∀ C, InDB (V := S.voc) ∅ Sup C → Legal M E l (Suppressable M E sg) C) (hnd : l.names.Nodup)
    {ρ : Trace (voc M E).toSignature} {ρN : Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hN : IsNum rd l inN ρ ρN)
    (hall : ∀ k, ∃ st σ, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some (some st, σ)) :
    ∀ k, ∃ xs σ, runA (ideal M E sg l inN X Cau Sup) ρ k = some (some (xs, k), σ) := fun k => by
  have hrun : ∀ k st, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some st → st.1.isSome := fun k st h => by
    obtain ⟨s, σ, h'⟩ := hall k; rw [h'] at h; cases h; rfl
  obtain ⟨s, σN, hk⟩ := hall k
  obtain ⟨σ, h, -⟩ := run_ideal (inN := inN) (P := fun _ => True) X Cau Sup hCau hSup hnd (fun _ _ _ _ => trivial) hρ hN (fun _ _ _ => trivial) hrun k _ hk
  exact ⟨s, σ, h⟩

/-- **The output of the ideal enforcer.** -/
theorem ideal_out {inN : ℕ → Set (U32 × List V)} (X : Ext.XProgram S.voc) (Cau Sup : Set U32)
    (hCau : ∀ C, InDB (V := S.voc) ∅ Cau C → Legal M E l (Causable M E sg) C)
    (hSup : ∀ C, InDB (V := S.voc) ∅ Sup C → Legal M E l (Suppressable M E sg) C)
    (hnd : l.names.Nodup)
    {ρ : Trace (voc M E).toSignature} {ρN : Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hN : IsNum rd l inN ρ ρN)
    (hrun : ∀ k st, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some st → st.1.isSome)
    {σo : Trace S.voc.toSignature} (hout : (EnfflashVerified.enforcer X Cau Sup).out ρN = some σo) :
    (∀ k, ∃ xs σ, runA (ideal M E sg l inN X Cau Sup) ρ k = some (some (xs, k), σ)) ∧
    ∃ σ' : Trace (voc M E).toSignature, σ'.length = ⊤ ∧
      (∀ k s σ, runA (ideal M E sg l inN X Cau Sup) ρ k = some (s, σ) → Prefix σ σ') ∧
      σ'.toStr.τ = σo.toStr.τ ∧
      (∀ i, ∀ ev ∈ σ'.D i, (∃ j, ev ∈ ρ.D j) ∨ ∃ C, InDB (V := S.voc) ∅ Cau C ∧ ev ∈ (visible M E l (Causable M E sg) C).1) ∧
      ∀ i n p args, l.names[p.val]? = some n → hidden n = false → rd n →
        (HasA σ'.toStr i n args ↔ HasB σo.toStr i p args) := by
  obtain ⟨f, hseq⟩ : ∃ f, ρN.seq = .inf f := by
    have := hN.1
    cases hs : ρN.seq with
    | fin l' => simp [Trace.length, hs, Seq.length] at this
    | inf f => exact ⟨f, rfl⟩
  simp only [Enforcer.out, hseq] at hout
  split_ifs at hout with hall hex
  cases hout
  have hσo := hex.choose_spec
  have hR := run_ideal (inN := inN) (P := fun ev => (∃ j, ev ∈ ρ.D j) ∨ ∃ C, InDB (V := S.voc) ∅ Cau C ∧ ev ∈ (visible M E l (Causable M E sg) C).1) X Cau Sup hCau hSup hnd
    (fun C hC ev h => .inr ⟨C, hC, h⟩) hρ hN (fun i ev h => .inl ⟨i, h⟩) hrun
  have hex' : ∀ k, ∃ xs σ, runA (ideal M E sg l inN X Cau Sup) ρ k = some (some (xs, k), σ) := fun k => by
    obtain ⟨stN, h⟩ := Option.isSome_iff_exists.1 (hall k)
    obtain ⟨σ, h1, -⟩ := hR k stN h
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (hrun k stN h)
    exact ⟨xs, σ, by rw [h1, hxs]; rfl⟩
  have hall' : ∀ k, (runA (ideal M E sg l inN X Cau Sup) ρ k).isSome := fun k => by
    obtain ⟨xs, σ, h⟩ := hex' k; rw [h]; rfl
  refine ⟨hex', (ideal M E sg l inN X Cau Sup).limit ρ hρ hall', rfl, fun k s σ h j q hq => ?_, ?_⟩
  · obtain ⟨-, L, hL⟩ := (ideal M E sg l inN X Cau Sup).run_spec ρ k _ h
    have hj : j < flen σ := by
      rw [flen_of_fin hL]
      have hq' : (Seq.fin L).get? j = some q := by rw [← hL]; exact hq
      exact (List.getElem?_eq_some_iff.1 hq').1
    have := (ideal M E sg l inN X Cau Sup).limitElem_spec ρ hall' j k _ h hj
    simp only at this; rw [hq] at this
    rw [Enforcer.limit_seq]; simp only [Seq.get?]; exact this.symm
  -- the elements of the two limits
  have key : ∀ i, let a := (ideal M E sg l inN X Cau Sup).limitElem ρ hall' i
      let b := (EnfflashVerified.enforcer X Cau Sup).limitElem ρN hall i
      a.1 = b.1 ∧ DR (S := S) rd l a.2 b.2 ∧ ∀ ev ∈ a.2, (∃ j, ev ∈ ρ.D j) ∨ ∃ C, InDB (V := S.voc) ∅ Cau C ∧ ev ∈ (visible M E l (Causable M E sg) C).1 := by
    intro i
    obtain ⟨stN, h⟩ := Option.isSome_iff_exists.1 (hall (i + 1))
    obtain ⟨σ, h1, L, LN, hL, hLN, hl, h2⟩ := hR _ _ h
    have hiN := ((EnfflashVerified.enforcer X Cau Sup).run_spec ρN _ _ h).1
    have hi := ((ideal M E sg l inN X Cau Sup).run_spec ρ _ _ h1).1
    have e1 := (ideal M E sg l inN X Cau Sup).limitElem_spec ρ hall' i _ _ h1 (by omega)
    have e2 := (EnfflashVerified.enforcer X Cau Sup).limitElem_spec ρN hall i _ _ h (by omega)
    simp only [hL, Seq.get?] at e1
    rw [hLN] at e2; simp only [Seq.get?] at e2
    exact h2 i _ _ e1 e2
  have hτo : ∀ i, hex.choose.seq.get? i = some ((EnfflashVerified.enforcer X Cau Sup).limitElem ρN hall i) := fun i => by
    rw [hσo]; rfl
  have hτ' : ∀ i, hex.choose.τ i = ((EnfflashVerified.enforcer X Cau Sup).limitElem ρN hall i).1 := fun i => by
    unfold Trace.τ; rw [hτo i]; rfl
  have hD' : ∀ i, hex.choose.D i = ((EnfflashVerified.enforcer X Cau Sup).limitElem ρN hall i).2 := fun i => by
    unfold Trace.D; rw [hτo i]; rfl
  refine ⟨funext fun i => ((key i).1.trans (hτ' i).symm : _), fun i ev hev => (key i).2.2 ev hev, fun i n p args hp hh hrd => ?_⟩
  have := (key i).2.1 n p args hp hh hrd
  rw [hasA_iff, hasB_iff, hD' i]; exact this

end

end EnfflashVerified.Gen.OnLoaded.Loop
