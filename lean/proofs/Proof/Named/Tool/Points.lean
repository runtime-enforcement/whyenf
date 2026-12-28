/-
  **The commands are the events that `μ` and `ν` change** (`points_eq`): the output that the statement reads off the
  commands (`named`) is the output of Algorithm 1 (`visible`).
-/
import Spec.Alg
import Proof.Named.Tool.Names
import Proof.Named.IdealOut
import EnfflashCore.EnforcerStep

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {sg : Efc.Sig} {c : Efc.Core.Compiled} {l : Efc.Core.Loaded}

/-- The names of the program, as the enforcer has them, and which of them it hides. -/
noncomputable abbrev hiddens (l : Efc.Core.Loaded) : List Bool := (l.names.map utf8).map fun n => decide (OwnName n)

theorem hiddens_iff {p : ℕ} : (hiddens l)[p]? = some false ↔ ∃ n, l.names[p]? = some n ∧ hidden n = false := by
  simp only [hiddens, List.map_map, List.getElem?_map, Option.map_eq_some_iff, Function.comp_apply, decide_eq_false_iff_not,
    own_iff, Bool.not_eq_true]

variable {A : Set (U32 × List V)} {xs : alloc.vec.Vec (U32 × (Row V))}

theorem mem_named (hnames : c.names = l.names) (h : Lists (fun r : (Row V) => r.val) (hiddens l) A xs.val)
    (hrow : ∀ x ∈ A, ∃ r : (Row V), r.val = x.2) {ev : Draft.Event (voc M E).toSignature} :
    ev ∈ named M E c xs ↔ hidden ev.e.1.1 = false ∧ ∃ x ∈ A, OnLoaded.Is M E l ev x := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨h3, h4⟩ := (h y).1 hy
    obtain ⟨n, hn, hh⟩ := hiddens_iff.1 h3
    simp only at h1 h2
    rw [hnames, hn] at h1; cases h1
    exact ⟨hh, _, h4, hn, h2⟩
  · rintro ⟨hh, ⟨p, args⟩, hx, h1, h2⟩
    obtain ⟨r, hr⟩ := hrow _ hx
    simp only at h1 h2 hr
    refine ⟨(p, r), (h _).2 ⟨hiddens_iff.2 ⟨_, h1, hh⟩, ?_⟩, ?_, ?_⟩
    · show (p, r.val) ∈ A
      rw [hr]; exact hx
    · simp only; rw [hnames]; exact h1
    · simp only; rw [h2, hr]

/-- The signature allows each command. -/
theorem commands_ok (hnames : c.names = l.names) (h : Lists (fun r : (Row V) => r.val) (hiddens l) A xs.val)
    {K : Set (voc M E).ℰ} {C : Set (U32 × List V)} (hsub : A ⊆ C) (hC : OnLoaded.Legal M E l K C) : Commands M E c K xs := by
  intro y hy
  obtain ⟨h3, h4⟩ := (h y).1 hy
  obtain ⟨n, hn, hh⟩ := hiddens_iff.1 h3
  rcases hC _ (hsub h4) with ⟨m, hm, hm'⟩ | ⟨ev, ⟨h1, h2⟩, h5⟩
  · simp only at hm; rw [hn] at hm; cases hm; rw [hh] at hm'; cases hm'
  · exact ⟨ev, ⟨by simp only at h1 ⊢; rw [hnames]; exact h1, h2⟩, h5⟩

/-- **The output**, for the events `D` that the engine got from the database `db`. -/
theorem points_eq (hnd : l.names.Nodup) (hnames : c.names = l.names) {db : DB (voc M E).toSignature}
    {D C N : Set (U32 × List V)} {cau sup : alloc.vec.Vec (U32 × (Row V))}
    (hC : OnLoaded.Legal M E l (Causable M E sg) C) (hN : OnLoaded.Legal M E l (Suppressable M E sg) N)
    (hD1 : ∀ x ∈ D, (∃ ev ∈ db, OnLoaded.Is M E l ev x) ∨ l.names[x.1.val]? = some "_tp")
    (hD2 : ∀ ev ∈ db, ∀ x, OnLoaded.Is M E l ev x → x ∈ D ∨ ev.e.1.1 = "tp" ∨ ev.e.1.1 = "ts")
    (hno : ∀ ev : Draft.Event (voc M E).toSignature, ev.e ∈ Causable M E sg → ev.e.1.1 ∈ l.names → ev.e.1.1 ≠ "_tp")
    (hns : ∀ ev : Draft.Event (voc M E).toSignature, ev.e ∈ Suppressable M E sg → ev.e.1.1 ≠ "tp" ∧ ev.e.1.1 ≠ "ts")
    (hrow : ∀ x ∈ C ∪ N, ∃ r : (Row V), r.val = x.2)
    (hc : Lists (fun r : (Row V) => r.val) (hiddens l) (C \ D) cau.val)
    (hs : Lists (fun r : (Row V) => r.val) (hiddens l) ((N ∩ D) \ C) sup.val) :
    (db \ named M E c sup) ∪ named M E c cau =
      (db \ (OnLoaded.visible M E l (Suppressable M E sg) N).1) ∪ (OnLoaded.visible M E l (Causable M E sg) C).1 := by
  ext ev
  simp only [Set.mem_union, Set.mem_sdiff]
  rw [mem_named hnames hc fun x hx => hrow x (.inl hx.1), mem_named hnames hs fun x hx => hrow x (.inr hx.1.1)]
  by_cases hh : hidden ev.e.1.1 = false
  swap
  · have h1 : ∀ (K : Set (voc M E).ℰ) B, ev ∉ (OnLoaded.visible M E l K B).1 := fun K B h => hh h.2.1
    have h2 := h1 (Causable M E sg) C; have h3 := h1 (Suppressable M E sg) N
    tauto
  by_cases hx : ∃ p : U32, l.names[p.val]? = some ev.e.1.1
  swap
  · have h0 : ∀ B : Set (U32 × List V), ¬ ∃ x ∈ B, OnLoaded.Is M E l ev x := fun B ⟨x, _, h, _⟩ => hx ⟨_, h⟩
    have h1 : ∀ (K : Set (voc M E).ℰ) B, ev ∉ (OnLoaded.visible M E l K B).1 := fun K B h => h0 B h.2.2
    have h2 := h1 (Causable M E sg) C; have h3 := h1 (Suppressable M E sg) N
    simp only [h0, h2, h3, and_false, not_false_eq_true, and_true]
  obtain ⟨p, hp⟩ := hx
  have key : ∀ B : Set (U32 × List V), (∃ x ∈ B, OnLoaded.Is M E l ev x) ↔ (p, ev.args) ∈ B := by
    intro B
    constructor
    · rintro ⟨⟨q, a⟩, hx, h1, h2⟩
      cases OnLoaded.names_inj hnd hp h1
      simp only at h2; rw [h2]; exact hx
    · intro h; exact ⟨_, h, hp, rfl⟩
  rw [key, key, OnLoaded.mem_visible hnd hC hp hh rfl, OnLoaded.mem_visible hnd hN hp hh rfl]
  simp only [hh, true_and, Set.mem_sdiff, Set.mem_inter_iff]
  by_cases h1 : (p, ev.args) ∈ C
  · simp only [h1, true_and, not_true, and_false, or_true, iff_true, not_false_eq_true, and_true]
    by_cases h2 : (p, ev.args) ∈ D
    · left
      rcases hD1 _ h2 with ⟨ev', hev', h3, h4⟩ | h3
      · simp only at h3 h4
        rw [hp] at h3
        rwa [OnLoaded.event_ext (Option.some.inj h3) h4.symm]
      · exfalso
        have hvis := (OnLoaded.mem_visible hnd hC hp hh rfl).2 h1
        simp only at h3; rw [hp] at h3
        exact hno ev hvis.1 (List.mem_of_getElem? hp) (Option.some.inj h3)
    · exact .inr h2
  · simp only [h1, false_and, or_false, not_false_eq_true, and_true]
    refine and_congr_right fun hev => not_congr ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rcases hD2 ev hev (p, ev.args) ⟨hp, rfl⟩ with h2 | h2
    · exact h2
    · exfalso
      have hvis := (OnLoaded.mem_visible hnd hN hp hh rfl).2 h
      have := hns ev hvis.1
      tauto

end

end EnfflashVerified.Gen
