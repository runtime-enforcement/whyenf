/-
  **The filters of excuses have their variables bound** (`excuse_binds`): each variable is one that the trigger of the
  rule binds, or is in each conjunction of the excuse's guards. So the duty's valuation, which has the values of
  `firstNums` of the trigger, gives `applies_sat` (`Proof/Excuse.lean`) what it asks (`excuse_bound`).
-/
import Proof.Compiler.LoadRules
import Proof.RuleBinds
import Proof.RulesBack
import Proof.Named.EfBinds

namespace EnfflashVerified.LoadProof
open Efc Efc.Load

variable {sf : St} {ord : AMap (List Nat)}

/-- More parameters bind a filter too. -/
theorem bindsFilter_mono {ps qs : List ℕ} {c : Core.Clause} (h : Check.bindsFilter ps c = true) (hs : ∀ n ∈ ps, n ∈ qs) :
    Check.bindsFilter qs c = true := by
  unfold Check.bindsFilter at h ⊢
  split
  · rename_i hg
    rw [if_pos hg] at h
    simp only [List.all_eq_true, List.contains_iff_mem] at h ⊢
    exact fun n hn => hs n (h n hn)
  · rename_i hg
    rw [if_neg hg] at h
    simp only [List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h ⊢
    exact fun k hk n hn => (h k hk n hn).imp (hs n) id

theorem moveStep_keeps (params : List String) (acc : List (List EF.GP) × EF.FE) (part : EF.FE) {g : List EF.GP}
    (h : ∃ g' ∈ acc.1, g ⊆ g') : ∃ g' ∈ (moveStep params acc part).1, g ⊆ g' := by
  obtain ⟨g', hg, hs⟩ := h
  unfold moveStep
  split
  · exact ⟨_, List.mem_map_of_mem hg, hs.trans (List.subset_append_left _ _)⟩
  · exact ⟨g', hg, hs⟩

theorem moves_keep (params : List String) {g : List EF.GP} : ∀ (parts : List EF.FE) (acc : List (List EF.GP) × EF.FE),
    (∃ g' ∈ acc.1, g ⊆ g') → ∃ g' ∈ (parts.foldl (moveStep params) acc).1, g ⊆ g'
  | [], _, h => h
  | p :: parts, acc, h => moves_keep params parts _ (moveStep_keeps params acc p h)

/-- A variable in a guard of the file is in a conjunction of the loaded clause. -/
theorem trigger_vars {c : EF.EClause} {params : List String} {rs : List Nat} {s t : St} {r : Core.Clause × List Nat}
    (h : Runs (Load.clause c params rs) s r t) (hok : Ok s) (hle : Le t sf) {x : String} {n : Nat}
    (hx : x ∈ c.patterns.flatMap guardVars) (hn : sf.vars.find x = some n) :
    ∃ k ∈ r.1.guards, n ∈ k.flatMap Check.atomVars := by
  obtain ⟨-, h2, -⟩ := clause_is h hok hle
  obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.1 hx
  have hne : c.patterns.isEmpty = false := by
    cases hc : c.patterns with
    | nil => rw [hc] at hg; cases hg
    | cons => rfl
  have hk := moves_keep params (split c.filter) (if c.patterns.isEmpty then [[]] else c.patterns, .bool true) (g := g)
    ⟨g, by rw [hne]; exact hg, List.Subset.refl _⟩
  obtain ⟨g', hg', hs⟩ := hk
  have hxg' : x ∈ guardVars g' := by
    simp only [guardVars, List.mem_flatMap] at hxg ⊢
    obtain ⟨γ, hγ, hx⟩ := hxg
    exact ⟨γ, hs hγ, hx⟩
  have hgne : g' ≠ [] := by rintro rfl; simp [guardVars] at hxg'
  have hmem : g' ∈ (guardFilterVariables c params).patterns.filter (!·.isEmpty) := by
    refine List.mem_filter.2 ⟨?_, by simpa using hgne⟩
    unfold guardFilterVariables
    dsimp only
    rw [if_neg]
    · exact hg'
    · intro hall
      exact hgne (List.isEmpty_iff.1 (List.all_eq_true.1 hall g' hg'))
  obtain ⟨k, hk, lo, hi, hc, -⟩ := conjsIs_mem h2 g' hmem
  exact ⟨k, hk, conj_num' hc x hxg' n hn⟩

/-- In a rule that passes `ruleBinds`, every conjunction has the variables of the first. -/
theorem first_of_any {r : Core.Rule} (hb : Check.ruleBinds r = true) {k : List Core.Atom} (hk : k ∈ r.trigger.guards) {n : Nat}
    (hn : n ∈ k.flatMap Check.atomVars) : n ∈ firstNums r.trigger := by
  unfold Check.ruleBinds at hb
  unfold firstNums
  split at hb
  · rename_i hg; rw [hg] at hk; cases hk
  · rename_i k' ks hg
    rw [hg]
    dsimp only
    rw [atomNums_eq]
    simp only [Bool.and_eq_true, Check.bindsExactly, List.all_eq_true, List.contains_iff_mem] at hb
    exact (hb.1.1.2 k hk).1 n hn

theorem forall₂_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hs, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, .head _, hab⟩
    · obtain ⟨a, ha, h⟩ := forall₂_right hs b h; exact ⟨a, .tail _ ha, h⟩

/-- The number of the excuse of a deferred effect. -/
def excuseOf : Core.When → Option Nat
  | .now => none
  | .delay _ e | .next _ e => some e

/-- **Excuses bind their filters**: in a loaded program whose rules pass the check, each variable of the filter of an
    excuse of the rule `r` is one that the trigger of `r` binds, or is in each conjunction of the excuse's guards. -/
theorem excuse_binds {pg : EF.Program} {l : Core.Loaded} (hl : Load.load pg = .ok l)
    (hr : ∀ r ∈ Check.rules l.prog, Check.ruleBinds r = true) :
    ∀ r ∈ Check.rules l.prog, ∀ e, excuseOf r.when = some e → ∀ cs, l.prog.excuses[e]? = some cs →
      ∀ c ∈ cs, Check.bindsFilter (firstNums r.trigger) c = true := by
  intro r hrm e he cs hcs c hc
  obtain ⟨s0, sf, ok0, st0, okf, -, -, -, -, -, -, hsecs, h0, -⟩ := load_full hl
  obtain ⟨sec, hsec, hrs⟩ := List.mem_flatMap.1 hrm
  obtain ⟨sd, -, -, hrules⟩ := forall₂_right hsecs sec hsec
  obtain ⟨i, -, rd, -, hof, -⟩ := forall₂_right hrules r hrs
  obtain ⟨⟨reads, rs, s1, t1, htr, h01, h1f⟩, -, -, -, e', hw, hx⟩ := hof
  have hee : e' = e := by
    cases hwn : r.when with
    | now => rw [hwn] at he; cases he
    | delay n x => rw [hwn] at he hw; cases he; exact hw.1.symm
    | next n x => rw [hwn] at he hw; cases he; exact hw.1.symm
  subst hee
  unfold ExcuseIs at hx
  split at hx
  · subst hx; rw [h0] at hcs; cases hcs; cases hc
  obtain ⟨-, cs', hcs', ⟨s2, t2, hex, h02, h2f⟩, -⟩ := hx
  rw [hcs] at hcs'; cases hcs'
  have ok1 := (h01 ok0).2.1
  have okt1 : Ok t1 := (clause_step htr ok1).2.1
  have ok2 := (h02 ok0).2.1
  have okt2 : Ok t2 := (excuses_step hex ok2).2.1
  have key := excuses_binds hex ok2 (h2f okt2).1 c hc
  have henv : ∀ n, (∃ x ∈ rd.trigger.patterns.flatMap guardVars, sf.vars.find x = some n) → n ∈ firstNums r.trigger := by
    rintro n ⟨x, hx, hn⟩
    obtain ⟨k, hk, hkn⟩ := trigger_vars htr ok1 (h1f okt1).1 hx hn
    exact first_of_any (hr r hrm) hk hkn
  refine bindsFilter_mono key fun n hn => ?_
  obtain ⟨x, hx, hn⟩ := List.mem_filterMap.1 hn
  exact henv n ⟨x, (List.mem_filter.1 hx).1, hn⟩

end EnfflashVerified.LoadProof

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

/-- **What `applies_sat` asks of the excuse `e` of the rule `r`**, for a valuation `E` that has the values of the
    variables that the trigger binds. -/
theorem excuse_bound (S : Sem V) {pg : Efc.EF.Program} {l : Efc.Core.Loaded} (hl : Efc.Load.load pg = .ok l)
    (hr : Efc.Check.ruleOk l = true) {r : Efc.Core.Rule} (hrm : r ∈ Efc.Check.rules l.prog) {e : ℕ}
    (he : LoadProof.excuseOf r.when = some e) {E : Draft.Val S.voc}
    (hE : ∀ n ∈ Efc.Load.firstNums r.trigger, ∀ x, u32 n = some x → E x ≠ none) :
    ∀ cs, l.prog.excuses[e]? = some cs → ∀ c ∈ cs, ∀ ec, liftClause c = some ec → Bound S {x | E x ≠ none} ec :=
  fun cs hcs c hc _ hec => bound_lift S hec (LoadProof.excuse_binds hl (rulePasses hr).binds r hrm e he cs hcs c hc) hE

end EnfflashVerified
