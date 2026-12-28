/-
  Algorithm 1 with the enforcer of `P`: the invariant of the run.
-/
import Paper.Proof.Run

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA proLoop iter proRange)
open Draft (REv Tables Obligation DKind EState Program Saturate mu nu due caused suppressed InDB shown noTP)

open Classical

variable {Voc : Vocabulary}

theorem getElem_snoc {α : Type} {l : List α} {p : α} {m : ℕ} (hm : m < (l ++ [p]).length) :
    (l ++ [p])[m] = if h : m < l.length then l[m] else p := by
  split_ifs with h
  · exact List.getElem_append_left h
  · have : m = l.length := by simp at hm; omega
    subst this; simp

theorem take_snoc {α : Type} {l : List α} {p : α} {j : ℕ} (hj : j ≤ l.length) :
    (l ++ [p]).take j = l.take j := List.take_append_of_le_length hj

/-- Appending to a finite trace. -/
theorem snoc?_fin {Sig : Signature} {σ : Trace Sig} {l : List (ℕ × DB Sig)} (hs : σ.seq = .fin l)
    {τ : ℕ} {D : DB Sig} (hD : D.Finite) (hτ : ∀ m (hm : m < l.length), l[m].1 ≤ τ) :
    ∃ σ', σ.snoc? τ D = some σ' ∧ σ'.seq = .fin (l ++ [(τ, D)]) := by
  have hc : σ.CanSnoc τ D := by
    refine ⟨⟨l, hs⟩, hD, fun τ' h => ?_⟩
    rw [Trace.lastTs?_of_fin hs] at h
    simp only [Option.mem_def, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (List.mem_of_getLast? hp)
    exact hτ m hm
  refine ⟨σ.snoc τ D hc, by rw [Trace.snoc?_eq, dif_pos hc], ?_⟩
  have hs' : Seq.fin (Classical.choose hc.1) = Seq.fin l := (Classical.choose_spec hc.1).symm.trans hs
  injection hs' with h
  simp only [Trace.snoc, h]

theorem len_fin {Sig : Signature} {σ : Trace Sig} {l : List (ℕ × DB Sig)} (hs : σ.seq = .fin l) :
    Trace.len σ = l.length := by
  simp [Trace.len, Trace.length, hs, Seq.length]

/-- The events of a database as pairs, as the enforcer reads them. -/
def raw (D : DB Voc.toSignature) : Set (REv Voc) := (fun ev => (ev.e, ev.args)) '' D

/-- The history that the enforcer has read, from the output. -/
def rawH (l : List (ℕ × DB Voc.toSignature)) : List (ℕ × Set (REv Voc)) := l.map fun p => (p.1, raw p.2)

theorem rawH_length (l : List (ℕ × DB Voc.toSignature)) : (rawH l).length = l.length := by simp [rawH]

theorem rawH_get (l : List (ℕ × DB Voc.toSignature)) {m : ℕ} (hm : m < (rawH l).length) :
    (rawH l)[m] = ((l[m]'(rawH_length l ▸ hm)).1, raw (l[m]'(rawH_length l ▸ hm)).2) := by simp [rawH]

theorem rawH_snoc (l : List (ℕ × DB Voc.toSignature)) (p : ℕ × DB Voc.toSignature) :
    rawH (l ++ [p]) = rawH l ++ [(p.1, raw p.2)] := by simp [rawH]

theorem raw_mem {D : DB Voc.toSignature} {ev : Event Voc.toSignature} : (ev.e, ev.args) ∈ raw D ↔ ev ∈ D := by
  constructor
  · rintro ⟨ev', h, he⟩
    have : ev' = ev := Event.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact this ▸ h
  · intro h; exact ⟨ev, h, rfl⟩

theorem mem_raw_iff {D : DB Voc.toSignature} {x : REv Voc} : x ∈ raw D ↔ ∃ ev ∈ D, (ev.e, ev.args) = x := Iff.rfl

theorem raw_shown {E : Set Voc.ℰ} {C : Set (REv Voc)} (h : InDB ∅ E C) : raw (shown ∅ E C h).1 = C := by
  ext x
  constructor
  · rintro ⟨ev, hev, rfl⟩; exact hev.2
  · intro hx
    exact ⟨⟨x.1, x.2, (h x hx (Set.notMem_empty _)).2⟩, ⟨Set.notMem_empty _, hx⟩, rfl⟩

/-- **The output of a call**, as pairs. -/
theorem raw_out {Cau Sup : Set Voc.ℰ} (D : DB Voc.toSignature) {C S : Set (REv Voc)} (hC : InDB ∅ Cau C)
    (hS : InDB ∅ Sup S) : raw ((D \ (shown ∅ Sup S hS).1) ∪ (shown ∅ Cau C hC).1) = (raw D \ S) ∪ C := by
  ext x
  constructor
  · rintro ⟨ev, ⟨h1, h2⟩ | h, rfl⟩
    · exact Or.inl ⟨⟨ev, h1, rfl⟩, fun hs => h2 ⟨Set.notMem_empty _, hs⟩⟩
    · exact Or.inr h.2
  · rintro (⟨⟨ev, h1, rfl⟩, h2⟩ | h)
    · exact ⟨ev, Or.inl ⟨h1, fun hs => h2 hs.2⟩, rfl⟩
    · exact ⟨⟨x.1, x.2, (hC x h (Set.notMem_empty _)).2⟩, Or.inr ⟨Set.notMem_empty _, h⟩, rfl⟩

theorem finite_of_raw {D : DB Voc.toSignature} (h : (raw D).Finite) : D.Finite :=
  h.of_finite_image fun a _ b _ hab => Event.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)

namespace Setup
variable (U : Setup Voc)

open TIn

/-- The record of the call of `Saturate` that produced the time-point `p`
    after the history `H`; its obligations are among `Ωc`. -/
def PtRec (H : List (ℕ × DB Voc.toSignature)) (p : ℕ × DB Voc.toSignature)
    (Ωc : Set (Obligation Voc)) : Prop :=
  ∃ (I : U.TIn) (Ω₀ : Set (Obligation Voc)) (C S : Set (REv Voc)) (Ω : Set (Obligation Voc)),
    I.H = rawH H ∧ I.τ = p.1 ∧ raw p.2 = (I.D \ S) ∪ C ∧ I.CallOut Ω₀ H.length C S Ω ∧ Ω ⊆ Ωc ∧
      ∀ x ∈ I.D, x.1 ∉ Set.range U.Ξ.cauN ∪ Set.range U.Ξ.supN

/-- The obligations that are due: `validate` always holds. -/
theorem due_eq {st : EState Voc} (hok : ∀ o ∈ st.Ω, ObOK U o) (τ : ℕ) (k : DKind × ℕ) :
    due U.P st τ k = {o ∈ st.Ω | o.due = k} := by
  ext o
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun u _ _ => ?_⟩⟩
  rw [(hok o h.1).2.2.1]; trivial

theorem suppressed_eq {O : Set (Obligation Voc)} (hok : ∀ o ∈ O, ObOK U o) : suppressed O = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨o, ho, hs, -⟩
  rw [(hok o ho).2.1] at hs; cases hs

theorem mem_caused {O : Set (Obligation Voc)} (hok : ∀ o ∈ O, ObOK U o) {e : REv Voc} :
    e ∈ caused O ↔ ∃ o ∈ O, o.e = e :=
  ⟨fun ⟨o, ho, _, he⟩ => ⟨o, ho, he⟩, fun ⟨o, ho, he⟩ => ⟨o, ho, (hok o ho).2.1, he⟩⟩

/-- **The invariant of Algorithm 1**, with the output `σ = l` so far, the state
    `st`, and the next time `now` at which `μ` or `ν` is called. -/
structure RInv (st : EState Voc) (σ : Trace Voc.toSignature) (l : List (ℕ × DB Voc.toSignature))
    (now : ℕ) : Prop where
  seq : σ.seq = .fin l
  tab : st.T = TablesOf U.L.lets (rawH l)
  noLet : ∀ m (hm : m < l.length), ∀ ev ∈ l[m].2, ¬ IsLet U.L.lets ev.e
  le_now : ∀ m (hm : m < l.length), l[m].1 ≤ now
  tf : (TVals U (rawH l)).Finite
  Ωf : st.Ω.Finite
  ok : ∀ o ∈ st.Ω, ObOK U o
  tp : ∀ o ∈ st.Ω, ∀ j (hj : j < l.length), o.due = (.tp, j) → o.e ∈ raw l[j].2
  ts : ∀ o ∈ st.Ω, ∀ t, o.due = (.ts, t) → t < now → ∃ j, ∃ hj : j < l.length, l[j].1 = t ∧
    o.e ∈ raw l[j].2 ∧ ∀ j' (hj' : j' < l.length), j < j' → t < l[j'].1
  gapNow : ∀ o ∈ st.Ω, o.due = (.tp, l.length) →
    ∃ h : 0 < l.length, now ≤ (l[l.length - 1]'(by omega)).1 + 1
  gap : ∀ o ∈ st.Ω, ∀ j (hj : j + 1 < l.length), o.due = (.tp, j + 1) →
    l[j + 1].1 ≤ (l[j]'(by omega)).1 + 1
  recs : ∀ j (hj : j < l.length), U.PtRec (l.take j) l[j] st.Ω

theorem RInv.init (now : ℕ) : U.RInv ⟨fun _ => ∅, fun _ => ∅, ∅⟩ Trace.empty [] now := by
  refine ⟨rfl, (TablesOf_nil _).symm, fun m hm => absurd hm (Nat.not_lt_zero _),
    fun m hm => absurd hm (Nat.not_lt_zero _), ?_, Set.finite_empty, ?_, ?_, ?_, ?_, ?_,
    fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · refine Set.finite_empty.subset ?_
    rintro x ⟨q, tr, h, -⟩; rw [show rawH ([] : List (ℕ × DB Voc.toSignature)) = [] from rfl, TablesOf_nil] at h; exact h
  all_goals intro o ho; exact absurd ho (Set.notMem_empty _)

variable {U}

/-- **A call that produces a time-point** at `now`; the next call is at `now'`. -/
theorem RInv.point {st : EState Voc} {σ : Trace Voc.toSignature} {l : List (ℕ × DB Voc.toSignature)}
    {now : ℕ} (hI : U.RInv st σ l now) (I : U.TIn) (hH : I.H = rawH l) (hτ : I.τ = now)
    (hDn : ∀ x ∈ I.D, x.1 ∉ Set.range U.Ξ.cauN ∪ Set.range U.Ξ.supN)
    (hC₀ : ∀ o ∈ st.Ω, o.due = (DKind.tp, l.length) → o.e ∈ I.C₀)
    {C S : Set (REv Voc)} {Ω : Set (Obligation Voc)} (hout : I.CallOut st.Ω l.length C S Ω)
    {D' : DB Voc.toSignature} (hD' : raw D' = (I.D \ S) ∪ C)
    (now' : ℕ) (hnow : now ≤ now') (hnow' : now' ≤ now + 1)
    (hts : now' = now + 1 → ∀ o ∈ st.Ω, o.due = (DKind.ts, now) → o.e ∈ I.C₀)
    {σ' : Trace Voc.toSignature} (hσ' : σ'.seq = .fin (l ++ [(now, D')])) :
    U.RInv ⟨TablesOf U.L.lets (rawH (l ++ [(now, D')])), st.TN, Ω⟩ σ' (l ++ [(now, D')]) now' := by
  set p : ℕ × DB Voc.toSignature := (now, D') with hp
  have hlen : (l ++ [p]).length = l.length + 1 := by simp
  -- the new obligations
  have hnew : ∀ o ∈ Ω, o ∉ st.Ω → ObOK U o ∧
      ((∃ n, 1 ≤ n ∧ o.due = (.ts, now + n)) ∨ (∃ n, 1 ≤ n ∧ o.due = (.tp, l.length + n))) := by
    intro o ho hno
    obtain ⟨h1, h2⟩ := hout.newΩ o ho hno
    rw [hτ] at h2; exact ⟨h1, h2⟩
  have hC : ∀ e ∈ C, e ∈ raw p.2 := fun e he => by
    rw [show raw p.2 = (I.D \ S) ∪ C from hD']; exact Or.inr he
  refine ⟨hσ', rfl, ?_, ?_, ?_, hout.finΩ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- no let events
    intro m hm ev hev
    rw [getElem_snoc] at hev
    split_ifs at hev with h
    · exact hI.noLet m h ev hev
    · have hev' : (ev.e, ev.args) ∈ (I.D \ S) ∪ C := hD' ▸ raw_mem.2 hev
      rcases hev' with ⟨h1, -⟩ | h1
      · exact (I.hD _ h1).2
      · exact (hout.goodC _ h1).2
  · intro m hm
    rw [getElem_snoc]; split_ifs with h
    · exact le_trans (hI.le_now m h) hnow
    · exact hnow
  · have := hout.tabs; rw [hH, hτ, ← hD'] at this; rw [rawH_snoc]; exact this
  · intro o ho
    by_cases h : o ∈ st.Ω
    · exact hI.ok o h
    · exact (hnew o ho h).1
  · -- time-point obligations
    intro o ho j hj hk
    rw [getElem_snoc]
    split_ifs with h
    · by_cases h' : o ∈ st.Ω
      · exact hI.tp o h' j h hk
      · rcases (hnew o ho h').2 with ⟨n, -, hn⟩ | ⟨n, hn1, hn⟩ <;> rw [hn] at hk <;>
          simp only [Prod.mk.injEq, reduceCtorEq, false_and] at hk
        omega
    · have hj' : j = l.length := by rw [hlen] at hj; omega
      subst hj'
      by_cases h' : o ∈ st.Ω
      · exact hC _ (hout.C₀_sub (hC₀ o h' hk))
      · rcases (hnew o ho h').2 with ⟨n, -, hn⟩ | ⟨n, hn1, hn⟩ <;> rw [hn] at hk <;>
          simp only [Prod.mk.injEq, reduceCtorEq, false_and] at hk
        omega
  · -- timestamp obligations
    intro o ho t hk ht
    by_cases h' : o ∈ st.Ω
    · by_cases htn : t < now
      · obtain ⟨j, hj, h1, h2, h3⟩ := hI.ts o h' t hk htn
        refine ⟨j, by rw [hlen]; omega, ?_, ?_, fun j' hj' hjj' => ?_⟩
        · rw [getElem_snoc, dif_pos hj]; exact h1
        · rw [getElem_snoc, dif_pos hj]; exact h2
        · rw [getElem_snoc]; split_ifs with h
          · exact h3 j' h hjj'
          · exact htn
      · have htn' : t = now := by omega
        subst htn'
        have hnow1 : now' = t + 1 := by omega
        refine ⟨l.length, by rw [hlen]; omega, ?_, ?_, fun j' hj' hjj' => ?_⟩
        · rw [getElem_snoc, dif_neg (lt_irrefl _)]
        · rw [getElem_snoc, dif_neg (lt_irrefl _)]
          exact hC _ (hout.C₀_sub (hts hnow1 o h' hk))
        · rw [hlen] at hj'; omega
    · rcases (hnew o ho h').2 with ⟨n, hn1, hn⟩ | ⟨n, -, hn⟩ <;> rw [hn] at hk <;>
        simp only [Prod.mk.injEq, reduceCtorEq, false_and] at hk
      omega
  · -- the gap before the next time-point
    intro o ho hk
    refine ⟨by rw [hlen]; omega, ?_⟩
    have : (l ++ [p])[(l ++ [p]).length - 1]'(by rw [hlen]; omega) = p := by
      rw [getElem_snoc, dif_neg (by rw [hlen]; omega)]
    rw [this]; omega
  · intro o ho j hj hk
    rw [getElem_snoc, getElem_snoc]
    by_cases h' : o ∈ st.Ω
    · split_ifs with h1 h2 h2
      · exact hI.gap o h' j h1 hk
      · omega
      · have hj' : j = l.length - 1 := by omega
        subst hj'
        have hl : l.length - 1 + 1 = l.length := by omega
        obtain ⟨h0, hle⟩ := hI.gapNow o h' (by rw [hk, hl])
        exact hle
      · omega
    · rcases (hnew o ho h').2 with ⟨n, -, hn⟩ | ⟨n, hn1, hn⟩ <;> rw [hn] at hk <;>
        simp only [Prod.mk.injEq, reduceCtorEq, false_and] at hk
      have : l.length + 1 ≤ j + 1 := by omega
      rw [hlen] at hj; omega
  · -- the records
    intro j hj
    rw [getElem_snoc]
    split_ifs with h
    · rw [take_snoc h.le]
      obtain ⟨I', Ω₀', C', S', Ω', h1, h2, h3, h4, h5, h6⟩ := hI.recs j h
      exact ⟨I', Ω₀', C', S', Ω', h1, h2, h3, h4, h5.trans hout.Ω_sub, h6⟩
    · have hj' : j = l.length := by rw [hlen] at hj; omega
      subst hj'
      rw [take_snoc le_rfl, List.take_length]
      exact ⟨I, st.Ω, C, S, Ω, hH, hτ, hD', hout, le_rfl, hDn⟩

/-- The enforcer of `P`, for the paper's instance. -/
noncomputable abbrev E (U : Setup Voc) : Enforcer Voc.toSignature U.Ξ.CauAll U.Ξ.Sup :=
  U.P.enforcer noTP ∅ U.Ξ.CauAll U.Ξ.Sup

/-- What the calls of `μ` and `ν` share: `Saturate` with the obligations `O` that are due. -/
theorem RInv.call {st : EState Voc} {σ : Trace Voc.toSignature} {l : List (ℕ × DB Voc.toSignature)}
    {τ : ℕ} (hI : U.RInv st σ l τ) {D : Set (REv Voc)} (hDf : D.Finite) (hDg : U.Good D)
    {O : Set (Obligation Voc)} (hO : O ⊆ st.Ω) (last : Bool) :
    ∃ (I : U.TIn) (C S : Set (REv Voc)) (Ω : Set (Obligation Voc)), I.H = rawH l ∧ I.τ = τ ∧ I.D = D ∧ I.C₀ = caused O ∧
      Saturate U.P noTP last σ.len ⟨st.T, τ, D, caused O, suppressed O⟩ st.TN st.Ω =
        some (TablesOf U.L.lets (rawH l ++ [(τ, (D \ S) ∪ C)]), C, S, Ω) ∧
      I.CallOut st.Ω l.length C S Ω ∧ InDB ∅ U.Ξ.CauAll C ∧ InDB ∅ U.Ξ.Sup S := by
  have hok : ∀ o ∈ O, ObOK U o := fun o ho => hI.ok o (hO ho)
  have hOg : U.Good (caused O) := by
    rintro e ⟨o, ho, -, rfl⟩; exact (hok o ho).1
  have hOf : (caused O).Finite := (hI.Ωf.image fun o => o.e).subset <| by
    rintro e ⟨o, ho, -, rfl⟩; exact ⟨o, hO ho, rfl⟩
  let I : U.TIn := ⟨⟨rawH l, τ, D, fun m hm ev hev => by
      rw [rawH_get] at hev
      obtain ⟨ev', h, rfl⟩ := hev
      exact hI.noLet m (rawH_length l ▸ hm) ev' h,
    fun m hm => by rw [rawH_get]; exact hI.le_now m (rawH_length l ▸ hm), hDg⟩, caused O, hOg, hDf, hOf, hI.tf⟩
  obtain ⟨C, S, Ω, hsat, hout⟩ := I.call_spec hI.Ωf
    (by rintro e ⟨o, ho, -, rfl⟩; exact (hok o ho).2.2.2) st.TN last l.length
  refine ⟨I, C, S, Ω, rfl, rfl, rfl, rfl, ?_, hout, fun x hx _ => ⟨hout.inC x hx, (hout.goodC x hx).1⟩,
    fun x hx _ => ⟨hout.inS x hx, (hout.goodS x hx).1⟩⟩
  rw [suppressed_eq U hok, hI.tab, len_fin hI.seq]; exact hsat

/-- **The call of `μ`** at `τ` with the input `Din`. -/
theorem RInv.muStep {st : EState Voc} {σ : Trace Voc.toSignature} {l : List (ℕ × DB Voc.toSignature)}
    {τ : ℕ} (hI : U.RInv st σ l τ) {Din : DB Voc.toSignature} (hDf : Din.Finite)
    (hDl : ∀ ev ∈ Din, ¬ IsLet U.L.lets ev.e)
    (hDn : ∀ ev ∈ Din, ev.e ∉ Set.range U.Ξ.cauN ∪ Set.range U.Ξ.supN) :
    ∃ st' C' S', (E U).μ (some st) σ.len τ Din = (some st', C', S') ∧
      ∃ σ', σ.snoc? τ ((Din \ S'.1) ∪ C'.1) = some σ' ∧
        U.RInv st' σ' (l ++ [(τ, (Din \ S'.1) ∪ C'.1)]) τ ∧ st.Ω ⊆ st'.Ω := by
  have hlen := len_fin hI.seq
  have hdue := U.due_eq hI.ok τ (.tp, σ.len)
  have hDg : U.Good (raw Din) := by
    rintro _ ⟨ev, hev, rfl⟩; exact ⟨ev.arity, hDl ev hev⟩
  obtain ⟨I, C, S, Ω, hH, hτ, hD, hC₀, hsat, hout, hC, hS⟩ := hI.call (hDf.image _) hDg
    (O := due U.P st τ (.tp, σ.len)) (fun o ho => ho.1) false
  have hD' := raw_out Din hC hS
  have hmu : mu U.P noTP st σ.len τ ((fun ev => (ev.e, ev.args)) '' Din) = some
      (⟨TablesOf U.L.lets (rawH (l ++ [(τ, (Din \ (shown ∅ U.Ξ.Sup S hS).1) ∪ (shown ∅ U.Ξ.CauAll C hC).1)])), st.TN, Ω⟩,
        C, S) := by
    unfold mu
    rw [rawH_snoc, hD']
    exact congrArg (Option.map _) hsat
  refine ⟨⟨TablesOf U.L.lets (rawH (l ++ [(τ, (Din \ (shown ∅ U.Ξ.Sup S hS).1) ∪ (shown ∅ U.Ξ.CauAll C hC).1)])), st.TN, Ω⟩,
    shown ∅ U.Ξ.CauAll C hC, shown ∅ U.Ξ.Sup S hS, ?_, ?_⟩
  · simp only [E, Program.enforcer, Option.bind_some, hmu]
    rw [dif_pos ⟨hC, hS⟩]
  · have hfin : ((raw Din \ S) ∪ C).Finite := ((hDf.image _).sdiff).union hout.finC
    obtain ⟨σ', h1, h2⟩ := snoc?_fin hI.seq (τ := τ) (finite_of_raw (hD' ▸ hfin)) hI.le_now
    refine ⟨σ', h1, hI.point I hH hτ ?_ (fun o ho hk => ?_) hout (hD'.trans (by rw [hD]; rfl)) τ
      le_rfl (by omega) (fun h => by omega) h2, hout.Ω_sub⟩
    · rw [hD]; rintro _ ⟨ev, hev, rfl⟩; exact hDn ev hev
    · rw [hC₀, U.mem_caused fun o ho => hI.ok o ho.1]
      exact ⟨o, by rw [hdue, hlen]; exact ⟨ho, hk⟩, rfl⟩

/-- **The call of `ν`** at `t`. -/
theorem RInv.nuStep {st : EState Voc} {σ : Trace Voc.toSignature} {l : List (ℕ × DB Voc.toSignature)}
    {t : ℕ} (hI : U.RInv st σ l t) :
    (∃ st', (E U).ν (some st) σ.len t = (some st', none) ∧ U.RInv st' σ l (t + 1) ∧ st.Ω ⊆ st'.Ω) ∨
      (∃ st' C', (E U).ν (some st) σ.len t = (some st', some C') ∧
        ∃ σ', σ.snoc? t C'.1 = some σ' ∧ U.RInv st' σ' (l ++ [(t, C'.1)]) (t + 1) ∧ st.Ω ⊆ st'.Ω) := by
  have hlen := len_fin hI.seq
  set O : Set (Obligation Voc) := due U.P st t (.tp, σ.len) ∪ due U.P st t (.ts, t) with hO
  have hOe : O = {o ∈ st.Ω | o.due = (.tp, l.length) ∨ o.due = (.ts, t)} := by
    rw [hO, U.due_eq hI.ok, U.due_eq hI.ok, hlen]; ext o; simp only [Set.mem_union, Set.mem_setOf_eq]; tauto
  by_cases hC : O = ∅
  · left
    have hnu : nu U.P noTP st σ.len t = some (st, none) := by
      unfold nu; exact if_pos hC
    refine ⟨st, by simp only [E, Program.enforcer, Option.bind_some, hnu], ?_, le_rfl⟩
    have hno : ∀ o ∈ st.Ω, o.due ≠ (.tp, l.length) ∧ o.due ≠ (.ts, t) := by
      intro o ho
      have : o ∉ O := by rw [hC]; exact Set.notMem_empty _
      rw [hOe] at this
      exact ⟨fun h => this ⟨ho, Or.inl h⟩, fun h => this ⟨ho, Or.inr h⟩⟩
    refine ⟨hI.seq, hI.tab, hI.noLet, fun m hm => le_trans (hI.le_now m hm) (by omega), hI.tf, hI.Ωf,
      hI.ok, hI.tp, ?_, ?_, hI.gap, hI.recs⟩
    · intro o ho t' hk ht'
      by_cases h : t' < t
      · exact hI.ts o ho t' hk h
      · have : t' = t := by omega
        subst this
        exact absurd hk (hno o ho).2
    · intro o ho hk
      exact absurd hk (hno o ho).1
  · right
    obtain ⟨I, C, S, Ω, hH, hτ, hD, hC₀, hsat, hout, hCd, -⟩ := hI.call Set.finite_empty
      (fun e he => absurd he (Set.notMem_empty _)) (O := O) (by rw [hOe]; exact fun o ho => ho.1) true
    have hD' : raw (shown ∅ U.Ξ.CauAll C hCd).1 = (∅ \ S) ∪ C := by rw [raw_shown]; simp
    have hnu : nu U.P noTP st σ.len t = some
        (⟨TablesOf U.L.lets (rawH (l ++ [(t, (shown ∅ U.Ξ.CauAll C hCd).1)])), st.TN, Ω⟩, some C) := by
      unfold nu
      rw [rawH_snoc, hD']
      exact (if_neg hC).trans (congrArg (Option.map _) hsat)
    refine ⟨⟨TablesOf U.L.lets (rawH (l ++ [(t, (shown ∅ U.Ξ.CauAll C hCd).1)])), st.TN, Ω⟩,
      shown ∅ U.Ξ.CauAll C hCd, ?_, ?_⟩
    · simp only [E, Program.enforcer, Option.bind_some, hnu]
      rw [dif_pos hCd]
    · obtain ⟨σ', h1, h2⟩ := snoc?_fin hI.seq (τ := t)
        (finite_of_raw (D := (shown ∅ U.Ξ.CauAll C hCd).1) (by rw [raw_shown]; exact hout.finC)) hI.le_now
      have hmem : ∀ o ∈ st.Ω, (o.due = (.tp, l.length) ∨ o.due = (.ts, t)) → o.e ∈ I.C₀ := by
        intro o ho hk
        have hoO : o ∈ O := by rw [hOe]; exact ⟨ho, hk⟩
        rw [hC₀]; exact ⟨o, hoO, (hI.ok o ho).2.1, rfl⟩
      exact ⟨σ', h1, hI.point I hH hτ (by rw [hD]; exact fun x hx => absurd hx (Set.notMem_empty _))
        (fun o ho hk => hmem o ho (Or.inl hk)) hout (hD'.trans (by rw [hD])) (t + 1) (by omega) le_rfl
        (fun _ o ho hk => hmem o ho (Or.inr hk)) h2, hout.Ω_sub⟩

/-- **The loop of line 4** over `t, …, t + m - 1`. -/
theorem RInv.proLoop : ∀ (m t : ℕ) {st : EState Voc} {σ : Trace Voc.toSignature}
    {l : List (ℕ × DB Voc.toSignature)}, U.RInv st σ l t →
    ∃ st' σ' l', proLoop (E U) (List.range' t m) (some st, σ) = some (some st', σ') ∧
      U.RInv st' σ' l' (t + m) ∧ st.Ω ⊆ st'.Ω ∧ l <+: l' ∧
      ∀ j (hj : j < l'.length), l.length ≤ j → t ≤ l'[j].1
  | 0, t, st, σ, l, hI => ⟨st, σ, l, rfl, hI, le_rfl, List.prefix_refl _, fun j hj h => by omega⟩
  | m + 1, t, st, σ, l, hI => by
    rw [List.range'_succ]
    rcases hI.nuStep with ⟨st1, hν, hI1, hΩ1⟩ | ⟨st1, C', hν, σ1, hs, hI1, hΩ1⟩
    · obtain ⟨st', σ', l', h1, h2, h3, h4, h5⟩ := RInv.proLoop m (t + 1) hI1
      refine ⟨st', σ', l', ?_, by rw [show t + (m + 1) = t + 1 + m by omega]; exact h2,
        hΩ1.trans h3, h4, fun j hj h => le_trans (Nat.le_succ t) (h5 j hj h)⟩
      simp only [EnfflashVerified.EfNew.proLoop, hν]; exact h1
    · obtain ⟨st', σ', l', h1, h2, h3, h4, h5⟩ := RInv.proLoop m (t + 1) hI1
      refine ⟨st', σ', l', ?_, by rw [show t + (m + 1) = t + 1 + m by omega]; exact h2,
        hΩ1.trans h3, (List.prefix_append l _).trans h4, fun j hj h => ?_⟩
      · simp only [EnfflashVerified.EfNew.proLoop, hν, hs, Option.bind_some]; exact h1
      · by_cases hj' : j = l.length
        · subst hj'
          obtain ⟨u, hu⟩ := h4
          have : l'[l.length] = (l ++ [(t, C'.1)])[l.length]'(by simp) := by
            simp only [← hu]; rw [List.getElem_append_left]
          rw [this]; simp
        · exact le_trans (Nat.le_succ t) (h5 j hj (by simp; omega))

section Input
variable (ρ : Trace Voc.toSignature) (hρ : ρ.length = ⊤)
  (hadm : Admissible (NewNames U.Ξ U.L.lets) ρ)
include hρ

theorem inf_of_top : ∃ f, ρ.seq = .inf f := by
  cases h : ρ.seq with
  | fin l => simp [Trace.length, h, Seq.length] at hρ
  | inf f => exact ⟨f, rfl⟩

theorem τ_mono (k : ℕ) : ρ.τ k ≤ ρ.τ (k + 1) := by
  obtain ⟨f, hf⟩ := inf_of_top ρ hρ
  have := ρ.mono k (f k) (f (k + 1)) (by simp [hf, Seq.get?]) (by simp [hf, Seq.get?])
  simpa [Trace.τ, hf, Seq.get?] using this

theorem τ_mono' {k k' : ℕ} (h : k ≤ k') : ρ.τ k ≤ ρ.τ k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (τ_mono ρ hρ _)

theorem D_finite (k : ℕ) : (ρ.D k).Finite := by
  obtain ⟨f, hf⟩ := inf_of_top ρ hρ
  have := ρ.finite k (f k) (by simp [hf, Seq.get?])
  simpa [Trace.D, hf, Seq.get?] using this

omit hρ in
theorem D_noLet (k : ℕ) (hadm : Admissible (NewNames U.Ξ U.L.lets) ρ) :
    ∀ ev ∈ ρ.D k, ¬ IsLet U.L.lets ev.e :=
  fun ev hev h => hadm k ev hev (Or.inl (Or.inl h))

theorem proRange_eq (k : ℕ) : proRange ρ k = List.range' (ρ.τ k) (ρ.τ (k + 1) - ρ.τ k) := by
  unfold proRange; rw [if_pos (by rw [hρ]; exact ENat.coe_lt_top _)]

include hadm in
/-- **One iteration** of the outer loop of Algorithm 1. -/
theorem RInv.iter (k : ℕ) {st : EState Voc} {σ : Trace Voc.toSignature}
    {l : List (ℕ × DB Voc.toSignature)} (hI : U.RInv st σ l (ρ.τ k)) :
    ∃ st' σ' l', iter (E U) ρ k (some st, σ) = some (some st', σ') ∧
      U.RInv st' σ' l' (ρ.τ (k + 1)) ∧ st.Ω ⊆ st'.Ω ∧ l <+: l' ∧ l.length < l'.length ∧
      ∀ j (hj : j < l'.length), l.length ≤ j → ρ.τ k ≤ l'[j].1 := by
  obtain ⟨st1, C', S', hμ, σ1, hs, hI1, hΩ1⟩ := hI.muStep (D_finite ρ hρ k) (D_noLet ρ k hadm)
    (fun ev hev h => hadm k ev hev (by rcases h with h | h; exact Or.inl (Or.inr h); exact Or.inr h))
  obtain ⟨st', σ', l', h1, h2, h3, h4, h5⟩ := RInv.proLoop (ρ.τ (k + 1) - ρ.τ k) (ρ.τ k) hI1
  have hk := τ_mono ρ hρ k
  refine ⟨st', σ', l', ?_, by rw [show ρ.τ k + (ρ.τ (k + 1) - ρ.τ k) = ρ.τ (k + 1) by omega] at h2; exact h2,
    hΩ1.trans h3, (List.prefix_append l _).trans h4, ?_, fun j hj h => ?_⟩
  · simp only [EnfflashVerified.EfNew.iter, hμ, hs, Option.bind_some, proRange_eq ρ hρ]; exact h1
  · have := h4.length_le; simp at this; omega
  · by_cases hj' : j = l.length
    · subst hj'
      obtain ⟨u, hu⟩ := h4
      have : l'[l.length] = (l ++ [(ρ.τ k, (ρ.D k \ S'.1) ∪ C'.1)])[l.length]'(by simp) := by
        simp only [← hu]; rw [List.getElem_append_left]
      rw [this]; simp
    · exact h5 j hj (by simp; omega)

include hadm in
/-- **The run of Algorithm 1** never fails. -/
theorem run_inv : ∀ k, ∃ st σ l, runA (E U) ρ k = some (some st, σ) ∧ U.RInv st σ l (ρ.τ k) ∧
    k ≤ l.length
  | 0 => ⟨⟨fun _ => ∅, fun _ => ∅, ∅⟩, Trace.empty, [], rfl, RInv.init U _, le_rfl⟩
  | k + 1 => by
    obtain ⟨st, σ, l, h1, h2, h3⟩ := run_inv k
    obtain ⟨st', σ', l', g1, g2, -, -, g5, -⟩ := RInv.iter ρ hρ hadm k h2
    exact ⟨st', σ', l', by simp only [runA, h1]; exact g1, g2, by omega⟩

include hadm in
/-- Later states extend earlier ones. -/
theorem run_later {K : ℕ} {st : EState Voc} {σ : Trace Voc.toSignature}
    {l : List (ℕ × DB Voc.toSignature)} (h : runA (E U) ρ K = some (some st, σ))
    (hI : U.RInv st σ l (ρ.τ K)) :
    ∀ d {st' : EState Voc} {σ' : Trace Voc.toSignature} {l' : List (ℕ × DB Voc.toSignature)},
      runA (E U) ρ (K + d) = some (some st', σ') → U.RInv st' σ' l' (ρ.τ (K + d)) →
      st.Ω ⊆ st'.Ω ∧ l <+: l' ∧ ∀ j (hj : j < l'.length), l.length ≤ j → ρ.τ K ≤ l'[j].1
  | 0, st', σ', l', h', hI' => by
    rw [Nat.add_zero, h] at h'
    injection h' with h''
    injection h'' with e1 e2
    injection e1 with e1
    subst e1 e2
    rw [Nat.add_zero] at hI'
    have hl : l = l' := by have := hI.seq.symm.trans hI'.seq; injection this
    subst hl
    exact ⟨le_rfl, List.prefix_refl _, fun j hj h => by omega⟩
  | d + 1, st', σ', l', h', hI' => by
    obtain ⟨st1, σ1, l1, h1, h2, -⟩ := run_inv ρ hρ hadm (K + d)
    obtain ⟨i1, i2, i3⟩ := run_later h hI d h1 h2
    obtain ⟨st2, σ2, l2, g1, g2, g3, g4, -, g6⟩ := RInv.iter ρ hρ hadm (K + d) h2
    have : runA (E U) ρ (K + (d + 1)) = some (some st2, σ2) := by
      rw [← add_assoc]; simp only [runA, h1]; exact g1
    rw [this] at h'
    injection h' with h''
    injection h'' with e1 e2
    injection e1 with e1
    subst e1 e2
    have hl : l2 = l' := by have := g2.seq.symm.trans hI'.seq; injection this
    subst hl
    refine ⟨i1.trans g3, i2.trans g4, fun j hj h => ?_⟩
    by_cases hj1 : j < l1.length
    · obtain ⟨u, hu⟩ := g4
      have : l2[j] = (l1 ++ u)[j]'(by rw [hu]; exact hj) := by simp only [hu]
      rw [this, List.getElem_append_left hj1]; exact i3 j hj1 h
    · exact le_trans (τ_mono' ρ hρ (by omega)) (g6 j hj (by omega))

end Input

end Setup

end Paper
