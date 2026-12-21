/-
  Finitely many values across time-points, part 2: for a compiled program that passes the
  check, `Saturate` succeeds from finitely many values and leaves finitely many.
-/
import Proof.Flows
import Proof.Commit

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable (S : Sem V)

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hp in
/-- The items of the program read back: definitions read back, filter lets, sections, rules. -/
theorem items_back {it : Paper.Item S.voc} (hit : it ∈ (readback S l prog kinds ws).prog.items) :
    (∃ d₀ ∈ l.prog.defs, ∃ d', liftDef d₀ = some d' ∧ it = defBack S (winOf ws) d') ∨
      (∃ t ∈ testsOf kinds, it = testBack S t) ∨ it ∈ secItems S 0 prog.sections.val := by
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  rcases List.mem_append.1 hit with hit | hit
  · obtain ⟨p, _, hi⟩ := List.mem_filterMap.1 hit
    rcases itemOf_cases S hi with ⟨d', hd', _, rfl⟩ | ⟨t, ht, _, rfl⟩
    · obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right hdefs hd'
      exact .inl ⟨d₀, hd₀, d', hl, rfl⟩
    · exact .inr (.inl ⟨t, ht, rfl⟩)
  · exact .inr (.inr hit)

theorem secItems_rule : ∀ (k : ℕ) (ss : List (engine.Section V)), ∀ it ∈ secItems S k ss,
    (∃ sk, it = .sec sk) ∨ ∃ i r, it = ruleBack S i r
  | _, [] => by simp [secItems]
  | k, s :: ss => by
    intro it hit
    simp only [secItems, List.mem_cons, List.mem_append, List.mem_map] at hit
    rcases hit with (rfl | ⟨⟨r, i⟩, _, rfl⟩) | hit
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨i, r, rfl⟩
    · exact secItems_rule _ ss it hit

include hok hA hp hk in
/-- **The lagged tables read back read relations of rows.** -/
theorem lag_back (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (B : Set V)
    (hc : constsOf S (readback S l prog kinds ws) ⊆ B) :
    ∀ ℓ p cols w c r, Paper.Item.table ℓ true p cols w c r ∈ (readback S l prog kinds ws).prog.items →
      Fin.LagOk (rowNames l) B c cols := by
  intro ℓ p cols w c r hit
  have hF := flowPasses hflow
  have hPs := EnfflashVerified.passes hok
  have hcc := constsIn_of S hc hit (c := c) (by simp [itemClauses])
  rcases items_back S hp hit with ⟨d₀, hd₀, d', hl, he⟩ | ⟨t, _, he⟩ | hs
  · cases defLift hl with
    | @lagged p₀ cols₀ a₀ b₀ c₀ p' cols' a' b' c' _ hcols _ _ hc' =>
      simp only [defBack, Paper.Item.table.injEq] at he
      obtain ⟨-, -, -, rfl, -, rfl, -⟩ := he
      have hconj := conjOk_lift hc' (hPs.conjDefs _ hd₀ c₀ (by simp [Efc.Check.defClauses]))
      unfold Fin.LagOk
      split
      · rename_i π φ hπ
        intro κ hκ
        obtain ⟨k₀, hk₀, k', hk', hκe⟩ := guard_src S hc' hconj hπ hκ
        rw [hπ] at hcc
        exact ⟨guardIn_back S (hF.laggedRows _ _ _ _ _ hd₀) hk₀ hk' hκe, hcc κ hκ⟩
      · rename_i φ hφ
        rcases clauseBack_eq S hconj with ⟨hn, _⟩ | ⟨π, he', _⟩
        · have := hF.laggedBare _ _ _ _ _ hd₀ (guards_nil hc' hn)
          subst this
          have : cols'.val = [] := List.forall₂_nil_left_iff.1 (liftList_some hcols)
          simp [colsBack, this]
        · rw [he'] at hφ; cases hφ
    | table => simp [defBack] at he
    | let_ => simp [defBack] at he
    | agg => simp [defBack] at he
  · simp [testBack] at he
  · rcases secItems_rule S 0 _ _ hs with ⟨_, he⟩ | ⟨_, _, he⟩
    · cases he
    · simp [ruleBack] at he

include hok hA hp hk in
/-- **`Saturate` succeeds from finitely many values, and leaves finitely many**: in the
    tables, in what is caused or suppressed, and (if there were finitely many) in the duties. -/
theorem saturate_step (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
    (last : Bool) (len : ℕ) (T : Paper.Tables S.voc) (Ω : Ext.Duties S.voc) (τ : ℕ)
    (D : Set (Paper.REv S.voc)) (O' : Set (Ext.Duty S.voc))
    (B₀ : Set V) (hB : B₀.Finite) (hc : constsOf S (readback S l prog kinds ws) ⊆ B₀)
    (hD : ∀ e ∈ D, e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B₀) (hT : Fin.tvals T ⊆ B₀)
    (hO : ∀ o ∈ O', ∀ d ∈ o.event.2, d ∈ B₀) (hΩ : Ω.Finite) :
    ∃ r, Ext.Saturate (readback S l prog kinds ws) last len T Ω τ D O' = some r ∧
      ∃ B', B₀ ⊆ B' ∧ B'.Finite ∧ Fin.tvals r.1.T ⊆ B' ∧ (∀ e ∈ r.2.1 ∪ r.2.2, ∀ d ∈ e.2, d ∈ B') ∧
        r.1.Ω.Finite := by
  set P := readback S l prog kinds ws
  have hF := flowPasses hflow
  obtain ⟨y, hy, B₁, h01, hB₁, hv₁, U, hU, hdU⟩ := sections_step S table hok hA hp hk stable hflow O hstab
    last len T τ D P.prog.sections (fun _ h => h) B₀ hB hc hD (fun q t row h d hd => hT ⟨q, t, row, h, hd⟩)
    (Ω, {e | ∃ o ∈ O', o.sign = .plus ∧ o.event = e}, {e | ∃ o ∈ O', o.sign = .minus ∧ o.event = e})
    (by rintro e (⟨o, ho, _, rfl⟩ | ⟨o, ho, _, rfl⟩) d hd <;> exact hO o ho d hd)
  set lv := secLevels stable l ⟨false, []⟩
  have hdefs : ∀ B, B₀ ⊆ B → ∀ d ∈ P.prog.defs, Fin.DefFlows (rowNames l) (stabOf stable) (lvlOf lv) B
      (tmsOf S P) (agsOf S P) (domsOf S P) d.2 := by
    intro B hB0 d hd
    rcases defs_back S table hok hA hp hk d hd with ⟨d₀, hd₀, d', hl, he⟩ | ⟨t, ht, he⟩
    · rw [he]
      have := defExtras_of S (hc.trans hB0) d hd
      rw [he] at this
      exact defFlows_back S stable hF hok hA hF.defLevels hd₀ hl _ B _ _ _ this
    · rw [he]
      exact test_notRow table hk ht
  have hM : ∀ q, lvlOf lv q ≤ (lv.map (fun x => x.2)).sum := fun q => levelOf_le lv _
  obtain ⟨B₂, h12, hB₂, hT₂⟩ := Fin.commit_vals P O (stabOf stable) hstab (tmsOf S P) (agsOf S P) (domsOf S P)
    (domsOf_finite S P) (rowNames l) (lvlOf lv) _ hM B₀ hdefs
    (fun B hB0 => lag_back S table hok hA hp hk stable hflow B (hc.trans hB0)) τ D y.2.1 y.2.2 B₁ hB₁ h01 T
    (hT.trans h01) (fun e he hn d hd => h01 (hD e he hn d hd)) (fun e he d hd => hv₁ e (Or.inl he) d hd)
  refine ⟨(⟨Ext.commit P T τ D y.2.1 y.2.2, y.1⟩, y.2), by unfold Ext.Saturate; rw [hy]; rfl,
    B₂, h01.trans h12, hB₂, hT₂,
    fun e he d hd => h12 (hv₁ e he d hd), (hΩ.union hU).subset hdU⟩

end

end EnfflashVerified
