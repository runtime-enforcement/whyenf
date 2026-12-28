/-
  **The ideal enforcer's output** (`ideal_out`): it is that of the enforcer over numbers, with the
  input's events that the program does not have and without the obligations' events.
-/
import Proof.Named.Ideal

namespace EnfflashVerified.Gen.OnLoaded
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore

variable {V : Type} [Vals V]

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {sg : Efc.Sig} {l : Efc.Core.Loaded} {S : Sem V}

theorem event_ext {ev ev' : Draft.Event (voc M E).toSignature} (h : ev.e.1.1 = ev'.e.1.1) (ha : ev.args = ev'.args) : ev = ev' := by
  refine Draft.Event.ext (Subtype.ext (Prod.ext h ?_)) ha
  have h1 : ev.args.length = ev.e.1.2 := ev.arity
  have h2 : ev'.args.length = ev'.e.1.2 := ev'.arity
  rw [← h1, ← h2, ha]

/-- The databases have the same events with a number that are not hidden. -/
def DR (l : Efc.Core.Loaded) (D : DB (voc M E).toSignature) (D' : DB S.voc.toSignature) : Prop :=
  ∀ n p args, l.names[p.val]? = some n → hidden n = false →
    ((∃ ev ∈ D, ev.e.1.1 = n ∧ ev.args = args) ↔ ∃ ev ∈ D', ev.e = p ∧ ev.args = args)

theorem hasA_iff {σ : Trace (voc M E).toSignature} {i : ℕ} {n : String} {args : List V} :
    HasA σ.toStr i n args ↔ ∃ ev ∈ σ.D i, ev.e.1.1 = n ∧ ev.args = args := by
  constructor
  · rintro ⟨_, ⟨ev, hev, rfl⟩, h1, h2⟩; exact ⟨ev, hev, congrArg Prod.fst h1, h2⟩
  · rintro ⟨ev, hev, rfl, rfl⟩; exact ⟨_, ⟨ev, hev, rfl⟩, by simp only [ev.arity], rfl⟩

theorem hasB_iff {σ : Trace S.voc.toSignature} {i : ℕ} {p : U32} {args : List V} :
    HasB σ.toStr i p args ↔ ∃ ev ∈ σ.D i, ev.e = p ∧ ev.args = args :=
  ⟨fun ⟨ev, hev, h⟩ => ⟨ev, hev, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
    fun ⟨ev, hev, h1, h2⟩ => ⟨ev, hev, by rw [h1, h2]⟩⟩

theorem names_inj (hnd : l.names.Nodup) {p q : U32} {n : String} (hp : l.names[p.val]? = some n)
    (hq : l.names[q.val]? = some n) : p = q := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hp
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hq
  exact UScalar.eq_of_val_eq ((List.Nodup.getElem_inj_iff hnd).1 (h2.trans h4.symm))

variable {A : Set (voc M E).ℰ} {C : Set (U32 × List V)}

theorem mem_visible (hnd : l.names.Nodup) (hL : Legal M E l A C) {n : String} {p : U32}
    (hp : l.names[p.val]? = some n) (hh : hidden n = false) {ev : Draft.Event (voc M E).toSignature} (hn : ev.e.1.1 = n) :
    ev ∈ (visible M E l A C).1 ↔ (p, ev.args) ∈ C := by
  constructor
  · rintro ⟨-, -, ⟨q, args⟩, hx, hq, ha⟩
    rw [hn] at hq
    cases names_inj hnd hp hq
    simp only at ha; rw [ha]; exact hx
  · intro hx
    rcases hL _ hx with ⟨m, hm, hm'⟩ | ⟨ev', ⟨hm, ha⟩, hA⟩
    · simp only at hm; rw [hp] at hm; cases hm; rw [hh] at hm'; cases hm'
    · simp only at hm ha
      rw [hp] at hm; cases hm
      have := event_ext hn ha.symm; subst this
      exact ⟨hA, hh, _, hx, hp, ha⟩

theorem visible_of (hL : Legal M E l A C) {n : String} {p : U32} {args : List V}
    (hp : l.names[p.val]? = some n) (hh : hidden n = false) (hx : (p, args) ∈ C) :
    ∃ ev ∈ (visible M E l A C).1, ev.e.1.1 = n ∧ ev.args = args := by
  rcases hL _ hx with ⟨m, hm, hm'⟩ | ⟨ev', ⟨hm, ha⟩, hA⟩
  · simp only at hm; rw [hp] at hm; cases hm; rw [hh] at hm'; cases hm'
  · simp only at hm ha
    rw [hp] at hm; cases hm
    exact ⟨ev', ⟨hA, hh, _, hx, hp, ha⟩, rfl, ha⟩

theorem visible_finite (hC : C.Finite) : (visible M E l A C).1.Finite := by
  refine (hC.biUnion (t := fun x => {ev | Is M E l ev x}) fun x _ => Set.Subsingleton.finite ?_).subset ?_
  · rintro ev ⟨h1, h2⟩ ev' ⟨h1', h2'⟩
    rw [h1] at h1'; exact event_ext (Option.some.inj h1') (h2.trans h2'.symm)
  · rintro ev ⟨-, -, x, hx, h⟩; exact Set.mem_biUnion hx h

theorem dr_visible (hnd : l.names.Nodup) (hL : Legal M E l A C) {F : Set U32} (hin : InDB (V := S.voc) ∅ F C) :
    DR (S := S) l (visible M E l A C).1 (toDB C) := by
  intro n p args hp hh
  constructor
  · rintro ⟨ev, hev, hn, rfl⟩
    have hx := (mem_visible hnd hL hp hh hn).1 hev
    exact ⟨⟨p, ev.args, (hin _ hx (Set.notMem_empty _)).2⟩, hx, rfl, rfl⟩
  · rintro ⟨ev, hev, rfl, rfl⟩
    exact visible_of hL hp hh hev

theorem dr_num {D : DB (voc M E).toSignature} {D' : DB S.voc.toSignature} (h : raw '' D' = numD M E l D) :
    DR (S := S) l D D' := by
  intro n p args hp hh
  have hx : (∃ ev ∈ D', ev.e = p ∧ ev.args = args) ↔ (p, args) ∈ raw '' D' := by
    constructor
    · rintro ⟨ev, h, rfl, rfl⟩; exact ⟨ev, h, rfl⟩
    · rintro ⟨ev, h, he⟩; cases he; exact ⟨ev, h, rfl, rfl⟩
  rw [hx, h]
  constructor
  · rintro ⟨ev, hev, hn, ha⟩; exact ⟨ev, hev, by rw [hn]; exact hp, ha⟩
  · rintro ⟨ev, hev, hn, ha⟩
    simp only at hn; rw [hp] at hn; exact ⟨ev, hev, (Option.some.inj hn).symm, ha⟩

/-- One time-point of `μ`. -/
theorem dr_mu (hnd : l.names.Nodup) {A' : Set (voc M E).ℰ} {N : Set (U32 × List V)} (hC : Legal M E l A C)
    (hN : Legal M E l A' N) {F F' : Set U32} (hinC : InDB (V := S.voc) ∅ F C) (hinN : InDB (V := S.voc) ∅ F' N)
    {D : DB (voc M E).toSignature} {D' : DB S.voc.toSignature} (h : raw '' D' = numD M E l D) :
    DR (S := S) l ((D \ (visible M E l A' N).1) ∪ (visible M E l A C).1) ((D' \ toDB N) ∪ toDB C) := by
  intro n p args hp hh
  have h1 := dr_visible hnd hC hinC n p args hp hh
  have h2 := dr_num (S := S) h n p args hp hh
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
def TR (l : Efc.Core.Loaded) (P : Draft.Event (voc M E).toSignature → Prop) (σ : Trace (voc M E).toSignature)
    (σN : Trace S.voc.toSignature) : Prop :=
  ∃ L LN, σ.seq = .fin L ∧ σN.seq = .fin LN ∧ L.length = LN.length ∧
    ∀ (i : ℕ) (a : ℕ × DB (voc M E).toSignature) (b : ℕ × DB S.voc.toSignature), L[i]? = some a → LN[i]? = some b → a.1 = b.1 ∧ DR (S := S) l a.2 b.2 ∧ ∀ ev ∈ a.2, P ev

variable {P : Draft.Event (voc M E).toSignature → Prop}

theorem TR.len {σ : Trace (voc M E).toSignature} {σN : Trace S.voc.toSignature} (h : TR (S := S) l P σ σN) :
    σ.len = σN.len := by
  obtain ⟨L, LN, h1, h2, h3, -⟩ := h
  rw [len_eq_flen h1, len_eq_flen h2, flen_of_fin h1, flen_of_fin h2, h3]

theorem canSnoc_of {Sig : Signature} {σ σ' : Trace Sig} {t : ℕ} {D : DB Sig} (h : σ.snoc? t D = some σ') : σ.CanSnoc t D := by
  rw [Trace.snoc?_eq] at h; split_ifs at h with hc; exact hc

theorem TR.snoc {σ : Trace (voc M E).toSignature} {σN σN' : Trace S.voc.toSignature} (h : TR (S := S) l P σ σN)
    {t : ℕ} {D : DB (voc M E).toSignature} {D' : DB S.voc.toSignature} (hs : σN.snoc? t D' = some σN')
    (hf : D.Finite) (hD : DR (S := S) l D D') (hP : ∀ ev ∈ D, P ev) :
    ∃ σ', σ.snoc? t D = some σ' ∧ TR (S := S) l P σ' σN' := by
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

theorem finite_of_toDB {C : Set (U32 × List V)} {F : Set U32} (h : InDB (V := S.voc) ∅ F C) (hf : (toDB (Voc := S.voc) C).Finite) :
    C.Finite := by rw [← raw_toDB h]; exact hf.image _

/-! ### Algorithm 1 -/

section
variable (X : Ext.XProgram S.voc) (Cau Sup : Set U32)

theorem num_none : ∀ (ts : List ℕ) (σ : Trace S.voc.toSignature) st,
    proLoop (EnfflashVerified.enforcer X Cau Sup) ts (none, σ) = some st → st.1 = none
  | [], σ, st, h => by cases h; rfl
  | t :: ts, σ, st, h => by
    simp only [proLoop] at h
    exact num_none ts σ st h

variable (hCau : ∀ C, InDB (V := S.voc) ∅ Cau C → Legal M E l (Causable M E sg) C)
  (hSup : ∀ C, InDB (V := S.voc) ∅ Sup C → Legal M E l (Suppressable M E sg) C) (hnd : l.names.Nodup)
  (hP : ∀ ev : Draft.Event (voc M E).toSignature, ev.e ∈ Causable M E sg → P ev)
include hCau hnd hP

theorem proLoop_ideal : ∀ (ts : List ℕ) (xs : Ext.XState S.voc) (σ : Trace (voc M E).toSignature) (σN : Trace S.voc.toSignature) stN,
    TR (S := S) l P σ σN → proLoop (EnfflashVerified.enforcer X Cau Sup) ts (some xs, σN) = some stN → stN.1.isSome →
    ∃ σ', proLoop (ideal M E sg l X Cau Sup) ts (some xs, σ) = some (stN.1, σ') ∧ TR (S := S) l P σ' stN.2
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
        obtain ⟨σ', h1, h2⟩ := proLoop_ideal ts xs' σ σN stN h hr hs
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
            (dr_visible hnd (hCau C hin) hin) (fun ev hev => hP ev hev.1)
          obtain ⟨σ', h3, h4⟩ := proLoop_ideal ts xs' σ1 σN1 stN h2 hr hs
          refine ⟨σ', ?_, h4⟩
          simp only [proLoop, ideal, hlen, hnu, if_pos hin]
          rw [h1]; exact h3
        · simp only [proLoop, EnfflashVerified.enforcer, hnu, dif_neg hin] at hr
          rw [num_none X Cau Sup ts σN stN hr] at hs; cases hs

include hSup

theorem iter_ideal {ρ : Trace (voc M E).toSignature} {ρN : Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hN : IsNum M E l ρ ρN) (hPρ : ∀ i, ∀ ev ∈ ρ.D i, P ev) (i : ℕ) (xs : Ext.XState S.voc) (σ : Trace (voc M E).toSignature)
    (σN : Trace S.voc.toSignature) stN (h : TR (S := S) l P σ σN)
    (hr : iter (EnfflashVerified.enforcer X Cau Sup) ρN i (some xs, σN) = some stN) (hs : stN.1.isSome) :
    ∃ σ', iter (ideal M E sg l X Cau Sup) ρ i (some xs, σ) = some (stN.1, σ') ∧ TR (S := S) l P σ' stN.2 := by
  have hlen := h.len
  obtain ⟨hNl, hNτ, hND⟩ := hN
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
        (fun ev hev => hev.elim (fun h => hPρ i ev h.1) fun h => hP ev h.1)
      obtain ⟨σ', h3, h4⟩ := proLoop_ideal X Cau Sup hCau hnd hP _ xs' σ1 σN1 stN h2 hr hs
      refine ⟨σ', ?_, h4⟩
      have hm' : mu1 (ideal M E sg l X Cau Sup) (ρ.τ i) (ρ.D i) (some xs, σ) = some (some xs', σ1) := by
        rw [show (fun ev : Draft.Event S.voc.toSignature => (ev.e, ev.args)) '' ρN.D i = _ from hND i] at hmu
        simp only [mu1, ideal, hlen, hmu, if_pos hin]
        rw [h1]; rfl
      rw [hm']; exact h3
    · simp only [mu1, EnfflashVerified.enforcer, hmu, dif_neg hin] at hm
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hm
      rw [num_none X Cau Sup _ _ stN hr] at hs; cases hs

theorem run_ideal {ρ : Trace (voc M E).toSignature} {ρN : Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hN : IsNum M E l ρ ρN) (hPρ : ∀ i, ∀ ev ∈ ρ.D i, P ev)
    (hrun : ∀ k st, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some st → st.1.isSome) :
    ∀ k stN, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some stN →
      ∃ σ, runA (ideal M E sg l X Cau Sup) ρ k = some (stN.1, σ) ∧ TR (S := S) l P σ stN.2
  | 0, stN, h => by
    cases h
    exact ⟨Trace.empty, rfl, [], [], rfl, rfl, rfl, fun i a b ha => by simp at ha⟩
  | k + 1, stN, h => by
    have hs := hrun _ _ h
    obtain ⟨⟨s, σN⟩, h0, h1⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨σ, h2, h3⟩ := run_ideal hρ hN hPρ hrun k _ h0
    obtain ⟨xs, rfl⟩ := Option.isSome_iff_exists.1 (hrun _ _ h0)
    obtain ⟨σ', h4, h5⟩ := iter_ideal X Cau Sup hCau hSup hnd hP hρ hN hPρ k xs σ σN stN h3 h1 hs
    exact ⟨σ', by rw [runA, h2]; exact h4, h5⟩

end

/-- **The output of the ideal enforcer.** -/
theorem ideal_out (X : Ext.XProgram S.voc) (Cau Sup : Set U32)
    (hCau : ∀ C, InDB (V := S.voc) ∅ Cau C → Legal M E l (Causable M E sg) C)
    (hSup : ∀ C, InDB (V := S.voc) ∅ Sup C → Legal M E l (Suppressable M E sg) C)
    (hnd : l.names.Nodup)
    {ρ : Trace (voc M E).toSignature} {ρN : Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hN : IsNum M E l ρ ρN)
    (hrun : ∀ k st, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some st → st.1.isSome)
    {σo : Trace S.voc.toSignature} (hout : (EnfflashVerified.enforcer X Cau Sup).out ρN = some σo) :
    (∀ k, ∃ xs σ, runA (ideal M E sg l X Cau Sup) ρ k = some (some xs, σ)) ∧
    ∃ σ' : Trace (voc M E).toSignature, σ'.length = ⊤ ∧
      (∀ k s σ, runA (ideal M E sg l X Cau Sup) ρ k = some (s, σ) → Prefix σ σ') ∧
      σ'.toStr.τ = σo.toStr.τ ∧
      (∀ i, ∀ ev ∈ σ'.D i, (∃ j, ev ∈ ρ.D j) ∨ ev.e ∈ Causable M E sg) ∧
      ∀ i n p args, l.names[p.val]? = some n → hidden n = false →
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
  have hR := run_ideal (P := fun ev => (∃ j, ev ∈ ρ.D j) ∨ ev.e ∈ Causable M E sg) X Cau Sup hCau hSup hnd
    (fun ev h => .inr h) hρ hN (fun i ev h => .inl ⟨i, h⟩) hrun
  have hex' : ∀ k, ∃ xs σ, runA (ideal M E sg l X Cau Sup) ρ k = some (some xs, σ) := fun k => by
    obtain ⟨stN, h⟩ := Option.isSome_iff_exists.1 (hall k)
    obtain ⟨σ, h1, -⟩ := hR k stN h
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (hrun k stN h)
    exact ⟨xs, σ, by rw [h1]; exact congrArg (fun z => some (z, σ)) hxs⟩
  have hall' : ∀ k, (runA (ideal M E sg l X Cau Sup) ρ k).isSome := fun k => by
    obtain ⟨xs, σ, h⟩ := hex' k; rw [h]; rfl
  refine ⟨hex', (ideal M E sg l X Cau Sup).limit ρ hρ hall', rfl, fun k s σ h j q hq => ?_, ?_⟩
  · obtain ⟨-, L, hL⟩ := (ideal M E sg l X Cau Sup).run_spec ρ k _ h
    have hj : j < flen σ := by
      rw [flen_of_fin hL]
      have hq' : (Seq.fin L).get? j = some q := by rw [← hL]; exact hq
      exact (List.getElem?_eq_some_iff.1 hq').1
    have := (ideal M E sg l X Cau Sup).limitElem_spec ρ hall' j k _ h hj
    simp only at this; rw [hq] at this
    rw [Enforcer.limit_seq]; simp only [Seq.get?]; exact this.symm
  -- the elements of the two limits
  have key : ∀ i, let a := (ideal M E sg l X Cau Sup).limitElem ρ hall' i
      let b := (EnfflashVerified.enforcer X Cau Sup).limitElem ρN hall i
      a.1 = b.1 ∧ DR (S := S) l a.2 b.2 ∧ ∀ ev ∈ a.2, (∃ j, ev ∈ ρ.D j) ∨ ev.e ∈ Causable M E sg := by
    intro i
    obtain ⟨stN, h⟩ := Option.isSome_iff_exists.1 (hall (i + 1))
    obtain ⟨σ, h1, L, LN, hL, hLN, hl, h2⟩ := hR _ _ h
    have hiN := ((EnfflashVerified.enforcer X Cau Sup).run_spec ρN _ _ h).1
    have hi := ((ideal M E sg l X Cau Sup).run_spec ρ _ _ h1).1
    have e1 := (ideal M E sg l X Cau Sup).limitElem_spec ρ hall' i _ _ h1 (by omega)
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
  refine ⟨funext fun i => ((key i).1.trans (hτ' i).symm : _), fun i ev hev => (key i).2.2 ev hev, fun i n p args hp hh => ?_⟩
  have := (key i).2.1 n p args hp hh
  rw [hasA_iff, hasB_iff, hD' i]; exact this

end

end EnfflashVerified.Gen.OnLoaded
