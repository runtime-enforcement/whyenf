/-
  Causing and suppressing events (`happen` in `enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EngineSpec

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type}

/-! ### Single rows of tables without window -/

theorem plain_means {cells : R → List V} {t : Table V R} {A : Set (List V)} (h : Plain cells t A) :
    ∃ s, Tab cells t s s ∧ Means cells t.window 0 s {x | x.1 = 0 ∧ x.2 ∈ A} := by
  obtain ⟨h₁, h₂, s, hT, h₄⟩ := h
  refine ⟨s, hT, ?_⟩
  rw [h₁]
  refine ⟨fun x hx => hx.1.le, fun l => ?_⟩
  rw [h₄]
  constructor
  · rintro ⟨r, hr, e⟩; exact ⟨0, rfl, r, hr, e⟩
  · rintro ⟨_, _, r, hr, e⟩; exact ⟨r, hr, e⟩

theorem plain_of_means {cells : R → List V} {t : Table V R} (hw : t.window = none)
    (hj : t.journal = none) {s₀ s : State R} (hT : Tab cells t s₀ s) {k : ℕ}
    {X : Set (ℕ × List V)} (hM : Means cells t.window k s X) :
    Plain cells t {l | ∃ k, (k, l) ∈ X} := by
  have := plain_of_tab hw hj hT
  convert this using 1
  rw [hw] at hM
  ext l
  exact (hM.2 l).symm

section
variable (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V} (hR : Rowlike I cells)
include hR

theorem plain_add {t : Table V R} {A : Set (List V)} (h : Plain cells t A) (r : R)
    (hw : (cells r).length = t.width.val) :
    Ret (Table.add K I t r) fun x => Plain cells x.2 (A ∪ {cells r}) ∧ x.2.width = t.width ∧
      (x.1 = false → x.2.rows = t.rows) := by
  obtain ⟨s, hT, hM⟩ := plain_means h
  refine (tab_add K I hR hT r hw hM).mono ?_
  rintro ⟨b, t'⟩ ⟨s', hT', hS, hM', hb⟩
  have := plain_of_means (no_window h.1 hS.window) (hS.journal.2 h.2.1) hT' hM'
  refine ⟨?_, hS.width, fun hbf => ?_⟩
  · convert this using 1
    ext l
    constructor
    · rintro (hl | rfl)
      · exact ⟨0, Or.inl ⟨rfl, hl⟩⟩
      · exact ⟨0, Or.inr rfl⟩
    · rintro ⟨k, hk | hk⟩
      · exact Or.inl hk.2
      · exact Or.inr (congrArg Prod.snd hk)
  · obtain ⟨_, hok⟩ := hT.ok
    obtain ⟨_, hok'⟩ := hT'.ok
    have : s'.rows = s.rows := by
      by_contra hne
      have hbt : b = true := hb.2 hne
      rw [show b = false from hbf] at hbt; cases hbt
    rw [hok.rows, ← this]; exact hok'.rows

theorem plain_remove {t : Table V R} {A : Set (List V)} (h : Plain cells t A) (r : R) :
    Ret (Table.remove K I t r) fun x => Plain cells x.2 (A \ {cells r}) ∧ x.2.width = t.width ∧
      (x.1 = false → x.2.rows = t.rows) := by
  obtain ⟨s, hT, hM⟩ := plain_means h
  refine (tab_remove K I hR hT r hM).mono ?_
  rintro ⟨b, t'⟩ ⟨s', hT', hS, hM', hb⟩
  have := plain_of_means (no_window h.1 hS.window) (hS.journal.2 h.2.1) hT' hM'
  refine ⟨?_, hS.width, fun hbf => ?_⟩
  · convert this using 1
    ext l
    constructor
    · rintro ⟨hl, hne⟩; exact ⟨0, ⟨rfl, hl⟩, hne⟩
    · rintro ⟨k, hk, hne⟩; exact ⟨hk.2, hne⟩
  · obtain ⟨_, hok⟩ := hT.ok
    obtain ⟨_, hok'⟩ := hT'.ok
    have : s'.rows = s.rows := by
      by_contra hne
      have hbt : b = true := hb.2 hne
      rw [show b = false from hbf] at hbt; cases hbt
    rw [hok.rows, ← this]; exact hok'.rows

end

/-! ### Events -/

/-- `p` is an event. -/
def IsEvent (G : Setup R V) (p : U32) : Prop :=
  (∃ t, G.kinds[p.val]? = some (.Rows t)) ∧ ∀ d ∈ G.prog.defs.val, defName d ≠ p

theorem IsEvent.lt {G : Setup R V} {p : U32} (h : IsEvent G p) : p.val < G.kinds.length := by
  obtain ⟨⟨t, ht⟩, _⟩ := h; exact (List.getElem?_eq_some_iff.1 ht).1

/-- The events of the semantics that `l` has, by name. -/
def evSet (cells : R → List V) (l : List (Finset R)) : Set (U32 × List V) :=
  {e | ∃ s, l[e.1.val]? = some s ∧ ∃ r ∈ s, cells r = e.2}

theorem evSet_insert {cells : R → List V} {l : List (Finset R)} {p : U32} {s : Finset R}
    (h : l[p.val]? = some s) (r : R) :
    evSet cells (l.set p.val (insert r s)) = evSet cells l ∪ {(p, cells r)} := by
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  ext ⟨q, c⟩
  unfold evSet
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq]
  rw [getElem?_set_u32 _ _ _ _ hlt]
  by_cases e : q = p
  · subst e
    rw [if_pos rfl, h]
    constructor
    · rintro ⟨_, h₀, r', hr', e⟩
      cases h₀
      rcases Finset.mem_insert.1 hr' with rfl | hr'
      · exact Or.inr ⟨rfl, e.symm⟩
      · exact Or.inl ⟨s, rfl, r', hr', e⟩
    · rintro (⟨_, h₀, r', hr', e⟩ | ⟨_, rfl⟩)
      · cases h₀; exact ⟨_, rfl, r', Finset.mem_insert_of_mem hr', e⟩
      · exact ⟨_, rfl, r, Finset.mem_insert_self _ _, rfl⟩
  · rw [if_neg e]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, _⟩)
      · exact h
      · exact absurd h e

theorem mem_evSet {cells : R → List V} (hi : Function.Injective cells) {l : List (Finset R)} {p : U32}
    {s : Finset R} (h : l[p.val]? = some s) (r : R) : (p, cells r) ∈ evSet cells l ↔ r ∈ s := by
  unfold evSet
  simp only [Set.mem_setOf_eq]
  rw [h]
  constructor
  · rintro ⟨_, h₀, r', hr', e⟩; cases h₀; rw [← hi e]; exact hr'
  · intro hr; exact ⟨s, rfl, r, hr, rfl⟩

/-- The events at a time-point. -/
def evRows (D N C : Set (U32 × List V)) (p : U32) : Set (List V) := {r | (p, r) ∈ (D \ N) ∪ C}

/-- Changing the table of an event keeps the invariant. -/
theorem Inv.event {G : Setup R V} (hG : Good G) {H : ℕ → engine.Def V → Table V R → Prop}
    {Fr : Paper.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    (hloc : IsLocal Fr)
    {E E' : U32 → Set (List V)} {rels : List (Relation V R)} {dirty active dirty' : List Bool}
    (M : Inv G H Fr E rels dirty active) {p : U32} (hp : IsEvent G p) {t t' : Table V R}
    (ht : rels[p.val]? = some (.Rows t)) (hw : t'.width = t.width)
    (hl : dirty'.length = dirty.length)
    (hd : t'.rows = t.rows ∧ dirty' = dirty ∨ ∃ rs, G.prog.readers.val[p.val]? = some rs ∧
      ∀ i : ℕ, dirty'[i]? = some true ↔ dirty[i]? = some true ∨ ∃ j ∈ rs.val, j.val = i ∧ i < dirty.length)
    (hP : Plain G.cells t' (E' p)) (hE : ∀ q, q ≠ p → E' q = E q) :
    Inv G H Fr E' (rels.set p.val (.Rows t')) dirty' active := by
  obtain ⟨rs, hrs⟩ := M.hasReaders hG ht
  refine M.step hG hloc ht hw (fun ⟨d, hd, e⟩ => absurd e (hp.2 d hd)) hl rfl hrs ?_ hP.rows.1 ?_ ?_
    (fun _ => hP) hE
  · intro j hj
    rcases hd with ⟨h, _⟩ | ⟨rs', hrs', h⟩
    · exact Or.inl h
    · right
      rintro ⟨r, hr, he⟩
      rw [hrs] at hrs'; cases hrs'
      have hlt : j < dirty.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hj).1
      have := (h j).2 (Or.inr ⟨r, hr, he, hlt⟩)
      rw [hj] at this; cases this
  · intro j d t₁ _ _ _
    refine ⟨id, fun hj => ⟨?_, rfl, fun _ _ => id⟩⟩
    rcases hd with ⟨_, rfl⟩ | ⟨rs', hrs', h⟩
    · exact hj
    · have hlt : j < dirty.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hj).1
      have h₁ : dirty[j]? ≠ some true := fun h' => by
        have := (h j).2 (Or.inl h'); rw [hj] at this; cases this
      rw [List.getElem?_eq_getElem hlt] at h₁ ⊢
      cases h₂ : dirty[j] with
      | false => rfl
      | true => rw [h₂] at h₁; exact absurd rfl h₁
  · intro j d hd' he; exact absurd he (hp.2 d (List.mem_of_getElem? hd'))

theorem Inv.eventTable {G : Setup R V} {H : ℕ → engine.Def V → Table V R → Prop}
    {Fr : Paper.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    {E : U32 → Set (List V)}
    {rels : List (Relation V R)} {dirty active : List Bool} (M : Inv G H Fr E rels dirty active)
    {p : U32} (hp : IsEvent G p) :
    ∃ t, rels[p.val]? = some (.Rows t) ∧ Plain G.cells t (E p) ∧ t.width.val = G.ar p := by
  obtain ⟨⟨t, ht⟩, hn⟩ := hp
  have hlt := (List.getElem?_eq_some_iff.1 ht).1
  rw [M.kinds.1] at hlt
  have := M.kinds.2 _ _ _ ht (List.getElem?_eq_getElem hlt)
  cases h : rels[p.val] with
  | Rows t' =>
    have hr : rels[p.val]? = some (.Rows t') := by rw [List.getElem?_eq_getElem hlt, h]
    exact ⟨t', hr, M.events p t' hn hr, M.width _ _ hr⟩
  | Test a c => rw [h] at this; exact this.elim
  | Check f => rw [h] at this; exact this.elim

/-- What `happen` leaves as it is. -/
def SameDuties (e e' : engine.Engine V R) : Prop :=
  e'.input = e.input ∧ e'.filled = e.filled ∧ e'.timed = e.timed ∧ e'.counted = e.counted ∧
    e'.len = e.len ∧ e'.last = e.last

theorem SameDuties.refl (e : engine.Engine V R) : SameDuties e e := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem SameDuties.trans {e₁ e₂ e₃ : engine.Engine V R} (h : SameDuties e₁ e₂) (h' : SameDuties e₂ e₃) :
    SameDuties e₁ e₃ :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

def signOf (b : Bool) : Paper.Sign := if b then .plus else .minus

/-- The state of the engine at a time-point at `τ`: it has the events `D`, and `C` and `N`
    have been caused and suppressed. -/
structure Run (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V)) (D : Set (U32 × List V))
    (e : engine.Engine V R) (C N : Set (U32 × List V)) : Prop where
  mid : Mid G τ T (evRows D N C) e.live.val e.rels.val e.dirty.val e.active.val
  caused : evSet G.cells e.caused.val = C
  suppressed : evSet G.cells e.suppressed.val = N
  events : ∀ x ∈ C ∪ N, IsEvent G x.1
  lens : e.caused.val.length = G.kinds.length ∧ e.suppressed.val.length = G.kinds.length
  /-- The relations with events are listed in `eventful`. -/
  listed : ∀ x ∈ evSet G.cells e.input.val ∪ C ∪ N, x.1 ∈ e.eventful.val
  inRange : ∀ q ∈ e.eventful.val, q.val < G.kinds.length

theorem inRange_push {l l' : List U32} {p : U32} {n : ℕ} (h : ∀ q ∈ l, q.val < n) (hl : l' = l ++ [p])
    (hp : p.val < n) : ∀ q ∈ l', q.val < n := by
  intro q hq
  rw [hl, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact h q hq
  · exact hp

/-- The list of the relations with events is longer in `e'` than in `e` if `b` is true, and never shorter. That
    is why the passes over a section end. -/
def Grows (b : Bool) (e e' : engine.Engine V R) : Prop :=
  e.eventful.val.length + (if b then 1 else 0) ≤ e'.eventful.val.length

theorem Grows.trans {b b' : Bool} {e₁ e₂ e₃ : engine.Engine V R} (h : Grows b e₁ e₂) (h' : Grows b' e₂ e₃) :
    Grows (b || b') e₁ e₃ := by
  unfold Grows at *
  cases b <;> cases b' <;> simp at * <;> omega

theorem listed_add {A B : Set (U32 × List V)} {l l' : List U32} {p : U32} {w : List V}
    (h : ∀ x ∈ A, x.1 ∈ l) (hl : l' = l ++ [p]) (hs : B ⊆ A ∪ {(p, w)}) : ∀ x ∈ B, x.1 ∈ l' := by
  intro x hx
  rw [hl, List.mem_append]
  rcases hs hx with hx | hx
  · exact Or.inl (h x hx)
  · rw [Set.mem_singleton_iff] at hx; subst hx; simp

section
variable (K : coll.Key V) (I : coll.Tuple R V) {G : Setup R V}
  (hR : Rowlike I G.cells) (hG : Good G)
include hR hG

theorem happen_spec {e : engine.Engine V R} {τ : ℕ} {T : U32 → Set (ℕ × List V)}
    {D C N : Set (U32 × List V)} (h : Run G τ T D e C N) (cause : Bool) {p : U32}
    (hp : IsEvent G p) (r : R) (hw : (G.cells r).length = G.ar p) :
    Ret (engine.Engine.happen K I e G.prog cause p r) fun x => SameDuties e x.2 ∧
      Run G τ T D x.2 (if cause then C ∪ {(p, G.cells r)} else C)
        (if cause then N else N ∪ {(p, G.cells r)}) ∧
      (x.1 = false ↔ (p, G.cells r) ∈ if cause then C else N) ∧
      (x.1 = false → x.2.dirty = e.dirty) ∧ Grows x.1 e x.2 := by
  obtain ⟨t, ht, hP, hwd⟩ := h.mid.eventTable hp
  have hev : ∀ x ∈ C ∪ N ∪ {(p, G.cells r)}, IsEvent G x.1 := by
    rintro x (hx | rfl)
    · exact h.events x hx
    · exact hp
  unfold engine.Engine.happen
  refine rgo (x := UScalar.cast .Usize p) rfl ?_
  cases cause with
  | true =>
    simp only [if_true]
    refine (index_mut_ret e.caused _ (by rw [cast_val, h.lens.1]; exact hp.lt)).bind ?_
    rintro ⟨s, back⟩ ⟨hs, hback⟩
    rw [cast_val] at hs hback
    dsimp only at hs hback
    refine rgo (x := r) rfl ?_
    refine rgo (x := (decide (r ∉ s), insert r s)) rfl ?_
    have hmem := mem_evSet hR.inj hs r
    rw [h.caused] at hmem
    have hC : evSet G.cells (back (insert r s)).val = C ∪ {(p, G.cells r)} := by
      rw [hback, evSet_insert hs, h.caused]
    refine rgo_if (fun hn => ?_) (fun hn => ?_)
    · have hn : r ∉ s := by simpa using hn
      refine (ret_push e.eventful p).bind fun ev hev_ => ?_
      have hrange := inRange_push h.inRange hev_ hp.lt
      have hlist : ∀ x ∈ evSet G.cells e.input.val ∪ (C ∪ {(p, G.cells r)}) ∪ N, x.1 ∈ ev.val :=
        listed_add h.listed hev_ fun x hx => by
          simp only [Set.mem_union, Set.mem_singleton_iff] at hx ⊢; tauto
      refine (table_mut_ret e.rels p ⟨t, ht⟩).bind ?_
      rintro ⟨t₁, back₁⟩ ⟨ht₁, hback₁⟩
      rw [ht] at ht₁
      have ht₁ : t = t₁ := by simpa using ht₁
      subst ht₁
      dsimp only at hback₁
      refine (plain_add K I hR hP r (hw.trans hwd.symm)).bind ?_
      rintro ⟨b, t₂⟩ ⟨hP₂, hw₂, hsame⟩
      dsimp only at hP₂ hw₂ hsame
      have hP₃ : Plain G.cells t₂ (evRows D N (C ∪ {(p, G.cells r)}) p) := by
        convert hP₂ using 1
        ext l
        unfold evRows
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq, true_and]
        tauto
      have hE : ∀ q, q ≠ p → evRows D N (C ∪ {(p, G.cells r)}) q = evRows D N C q := by
        intro q hq; ext l; unfold evRows
        simp [hq]
      refine rgo_if (fun hb => ?_) (fun hb => ?_)
      · refine (index_ret G.prog.readers _ (by rw [cast_val, hG.readersLen]; exact hp.lt)).bind fun rs hrs => ?_
        rw [cast_val] at hrs
        refine (mark_spec e.dirty rs (by rw [h.mid.dirtyLen]; exact hG.readersOk rs (List.mem_of_getElem? hrs))).bind ?_
        rintro dirty' ⟨hl, hd⟩
        refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, hC, h.suppressed, ?_, by dsimp only; rw [hback, List.length_set]; exact h.lens, hlist, hrange⟩, ?_⟩
        · dsimp only
          rw [hback₁]
          exact h.mid.event hG (fresh_isLocal G τ T) hp ht hw₂ hl (Or.inr ⟨rs, hrs, hd⟩) hP₃ hE
        · rintro x (hx | hx)
          · exact hev x (hx.imp_left Or.inl)
          · exact hev x (Or.inl (Or.inr hx))
        · simp [hmem, hn, Grows, hev_]
      · have hb : b = false := by simpa using hb
        refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, hC, h.suppressed, ?_, by dsimp only; rw [hback, List.length_set]; exact h.lens, hlist, hrange⟩, ?_⟩
        · dsimp only
          rw [hback₁]
          exact h.mid.event hG (fresh_isLocal G τ T) hp ht hw₂ rfl (Or.inl ⟨hsame hb, rfl⟩) hP₃ hE
        · rintro x (hx | hx)
          · exact hev x (hx.imp_left Or.inl)
          · exact hev x (Or.inl (Or.inr hx))
        · simp [hmem, hn, Grows, hev_]
    · have hn : r ∈ s := by simpa using hn
      have hCC : C ∪ {(p, G.cells r)} = C :=
        Set.union_eq_self_of_subset_right (by rintro _ rfl; exact hmem.2 hn)
      refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, hC, h.suppressed, ?_, by dsimp only; rw [hback, List.length_set]; exact h.lens, by rw [hCC]; exact h.listed, h.inRange⟩, ?_⟩
      · rw [hCC]; exact h.mid
      · rw [hCC]; exact h.events
      · simp [hmem, hn, Grows]
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine (index_mut_ret e.suppressed _ (by rw [cast_val, h.lens.2]; exact hp.lt)).bind ?_
    rintro ⟨s, back⟩ ⟨hs, hback⟩
    rw [cast_val] at hs hback
    dsimp only at hs hback
    refine rgo (x := r) rfl ?_
    refine rgo (x := (decide (r ∉ s), insert r s)) rfl ?_
    have hmem := mem_evSet hR.inj hs r
    rw [h.suppressed] at hmem
    have hN : evSet G.cells (back (insert r s)).val = N ∪ {(p, G.cells r)} := by
      rw [hback, evSet_insert hs, h.suppressed]
    have hev' : ∀ x ∈ C ∪ (N ∪ {(p, G.cells r)}), IsEvent G x.1 := by
      rw [← Set.union_assoc]; exact hev
    have hE : ∀ q, q ≠ p → evRows D (N ∪ {(p, G.cells r)}) C q = evRows D N C q := by
      intro q hq; ext l; unfold evRows
      simp [hq]
    refine rgo_if (fun hn => ?_) (fun hn => ?_)
    · have hn : r ∉ s := by simpa using hn
      refine (ret_push e.eventful p).bind fun ev hev_ => ?_
      have hrange := inRange_push h.inRange hev_ hp.lt
      have hlist : ∀ x ∈ evSet G.cells e.input.val ∪ C ∪ (N ∪ {(p, G.cells r)}), x.1 ∈ ev.val :=
        listed_add h.listed hev_ fun x hx => by
          simp only [Set.mem_union, Set.mem_singleton_iff] at hx ⊢; tauto
      refine (index_ret e.caused _ (by rw [cast_val, h.lens.1]; exact hp.lt)).bind fun c hc => ?_
      rw [cast_val] at hc
      have hmemC := mem_evSet hR.inj hc r
      rw [h.caused] at hmemC
      refine rgo (x := decide (r ∈ c)) rfl ?_
      refine rgo_if (fun hin => ?_) (fun hin => ?_)
      · have hin : r ∈ c := by simpa using hin
        refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, h.caused, hN, hev', by dsimp only; rw [hback, List.length_set]; exact h.lens, hlist, hrange⟩, ?_⟩
        · have : evRows D (N ∪ {(p, G.cells r)}) C = evRows D N C := by
            funext q
            by_cases hq : q = p
            · subst hq
              ext l; unfold evRows
              simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
                Prod.mk.injEq, true_and]
              have : l = G.cells r → (q, l) ∈ C := fun e => by rw [e]; exact hmemC.2 hin
              tauto
            · exact hE q hq
          rw [this]; exact h.mid
        · simp [hmem, hn, Grows, hev_]
      · have hin : r ∉ c := by simpa using hin
        refine (table_mut_ret e.rels p ⟨t, ht⟩).bind ?_
        rintro ⟨t₁, back₁⟩ ⟨ht₁, hback₁⟩
        rw [ht] at ht₁
        have ht₁ : t = t₁ := by simpa using ht₁
        subst ht₁
        dsimp only at hback₁
        refine (plain_remove K I hR hP r).bind ?_
        rintro ⟨b, t₂⟩ ⟨hP₂, hw₂, hsame⟩
        dsimp only at hP₂ hw₂ hsame
        have hP₃ : Plain G.cells t₂ (evRows D (N ∪ {(p, G.cells r)}) C p) := by
          convert hP₂ using 1
          ext l
          unfold evRows
          simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
            Prod.mk.injEq, true_and]
          have : l = G.cells r → (p, l) ∉ C := fun e => by rw [e]; exact fun h => hin (hmemC.1 h)
          tauto
        refine rgo_if (fun hb => ?_) (fun hb => ?_)
        · refine (index_ret G.prog.readers _ (by rw [cast_val, hG.readersLen]; exact hp.lt)).bind fun rs hrs => ?_
          rw [cast_val] at hrs
          refine (mark_spec e.dirty rs (by rw [h.mid.dirtyLen]; exact hG.readersOk rs (List.mem_of_getElem? hrs))).bind ?_
          rintro dirty' ⟨hl, hd⟩
          refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, h.caused, hN, hev', by dsimp only; rw [hback, List.length_set]; exact h.lens, hlist, hrange⟩, ?_⟩
          · dsimp only
            rw [hback₁]
            exact h.mid.event hG (fresh_isLocal G τ T) hp ht hw₂ hl (Or.inr ⟨rs, hrs, hd⟩) hP₃ hE
          · simp [hmem, hn, Grows, hev_]
        · have hb : b = false := by simpa using hb
          refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, h.caused, hN, hev', by dsimp only; rw [hback, List.length_set]; exact h.lens, hlist, hrange⟩, ?_⟩
          · dsimp only
            rw [hback₁]
            exact h.mid.event hG (fresh_isLocal G τ T) hp ht hw₂ rfl (Or.inl ⟨hsame hb, rfl⟩) hP₃ hE
          · simp [hmem, hn, Grows, hev_]
    · have hn : r ∈ s := by simpa using hn
      have hNN : N ∪ {(p, G.cells r)} = N :=
        Set.union_eq_self_of_subset_right (by rintro _ rfl; exact hmem.2 hn)
      refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, h.caused, hN, hev', by dsimp only; rw [hback, List.length_set]; exact h.lens, by rw [hNN]; exact h.listed, h.inRange⟩, ?_⟩
      · rw [hNN]; exact h.mid
      · simp [hmem, hn, Grows]

end

end EnfflashCore
