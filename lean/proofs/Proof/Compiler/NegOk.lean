/-
  What `negOk` (a check of the compiler) gives the proof of negative switches (`negOk_spec`).
-/
import Proof.Compiler.NegHyp

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

theorem negIn_of_all {m : Enf.LetMap} {G : List String}
    (h : m.all (fun x => x.2.switchNeg.isNone || G.contains x.1) = true) : NegIn m G := by
  intro e df hf hs
  have := List.all_eq_true.1 h _ (amap_find_mem hf)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with h1 | h1
  · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hs; cases hs
  · exact h1

theorem negLets_some {tnf : Enf.TNFormula} {x : String} (hx : x ∈ EF.negLets tnf) {tl : Enf.TLet}
    (htl : AMap.find tnf.letMap x = some tl) : tl.switchNeg.isSome = true := by
  have := (List.mem_filter.1 hx).2
  rw [htl] at this; exact this

/-- **What `negOk` gives**: the negative switches of the replays' maps are those of the lets
    `negLets`, which name no obligation and no renamed name, read the future and have a body for
    their `_neg` variant, whose `_pos` and `_neg` items are in the program; no clause, rule or
    effect reads such a let or its `_pos` version, nor do the bodies, the held lets and the
    formula read a `_pos` version. -/
theorem negOk_spec {lf : LFormula TVar} {tnf : Enf.TNFormula} {pg : EF.Program} (h : EF.negOk lf tnf pg = true) :
    (∀ c m f d, tnf.mainReplay = some (c, m, f, d) → NegIn m (EF.negLets tnf)) ∧
    (∀ r dr p, (r, dr) ∈ tnf.letChecks → p ∈ r.parts → NegIn p.m (EF.negLets tnf)) ∧
    NegClean (EF.negLets tnf) ∧
    (∀ x ∈ EF.negLets tnf, ∃ tl, AMap.find tnf.letMap x = some tl ∧ tl.future = true ∧ tl.bodyNeg.isSome = true ∧
      EF.san (x ++ "_pos") ∈ pg.items.map EF.Item.defName ∧ EF.san (x ++ "_neg") ∈ pg.items.map EF.Item.defName) ∧
    (∀ n ∈ ((pg.items.flatMap EF.Item.clauses ++ pg.rules.map (·.trigger)).flatMap EF.clauseNames ++
        pg.rules.flatMap (fun r => r.validate.toList.flatMap EF.feNames) ++ pg.rules.map (·.event)),
      ∀ x ∈ EF.negLets tnf, n ≠ EF.san x ∧ n ≠ EF.san (x ++ "_pos")) ∧
    (∀ d ∈ lf.lets, ∀ n ∈ fNames d.body, ∀ x ∈ EF.negLets tnf, EF.san n ≠ EF.san (x ++ "_pos")) ∧
    (∀ n ∈ fNames lf.formula, ∀ x ∈ EF.negLets tnf, EF.san n ≠ EF.san (x ++ "_pos")) ∧
    (∀ c m f d, tnf.mainReplay = some (c, m, f, d) → ∀ ld ∈ c.2.2, ∀ n ∈ fNames ld.body,
      ∀ x ∈ EF.negLets tnf, EF.san n ≠ EF.san (x ++ "_pos")) ∧
    EF.negNamesOk lf tnf = true := by
  unfold EF.negOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hp⟩, hG⟩, hn⟩, hl⟩, hf⟩, hh⟩, hnn⟩ := h
  refine ⟨fun c m f d hmr => ?_, fun r dr p hrd hpp => ?_, fun x hx => ?_, fun x hx => ?_,
    fun n hn' x hx => ?_, fun d hd n hn' x hx => ?_, fun n hn' x hx => ?_, fun c m f d hmr ld hld n hn' x hx => ?_,
    hnn⟩
  · rw [hmr] at hm; exact negIn_of_all hm
  · exact negIn_of_all (List.all_eq_true.1 (List.all_eq_true.1 hp _ hrd) p hpp)
  · have := List.all_eq_true.1 hG x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
    obtain ⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, -⟩, -⟩ := this
    refine ⟨h1, h2, ?_, ?_⟩
    · intro hm; simp [hm] at h3
    · intro hm; simp [hm] at h4
  · have := List.all_eq_true.1 hG x hx
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    obtain ⟨⟨⟨⟨⟨⟨h0, -⟩, -⟩, -⟩, -⟩, h5⟩, h6⟩ := this
    split at h0
    · next tl htl =>
      simp only [Bool.and_eq_true] at h0
      exact ⟨tl, htl, h0.1, h0.2, h5, h6⟩
    · cases h0
  · have := List.all_eq_true.1 hn n hn'
    have hnm : n ∉ (EF.negLets tnf).flatMap fun x => [EF.san x, EF.san (x ++ "_pos")] := by
      intro hm; simp only [Bool.not_eq_true'] at this
      rw [List.contains_iff_mem.2 hm] at this; cases this
    refine ⟨fun e => hnm (List.mem_flatMap.2 ⟨x, hx, by simp [e]⟩), fun e => hnm (List.mem_flatMap.2 ⟨x, hx, by simp [e]⟩)⟩
  · have := List.all_eq_true.1 (List.all_eq_true.1 hl d hd) n hn'
    have := List.all_eq_true.1 this x hx
    simpa using this
  · have := List.all_eq_true.1 (List.all_eq_true.1 hf n hn') x hx
    simpa using this
  · rw [hmr] at hh
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hh ld hld) n hn') x hx
    simpa using this

/-- **What `negNamesOk` gives**: the lets with a negative switch are lets of the formula, their
    `_pos` and `_neg` names name no obligation once sanitized and are distinct from each other and
    from the lets', and no trigger or effect reads a `_pos` name. -/
theorem negNamesOk_spec {lf : LFormula TVar} {tnf : Enf.TNFormula} (h : EF.negNamesOk lf tnf = true) :
    (∀ x ∈ EF.negLets tnf, (∃ d ∈ lf.lets, d.name = x) ∧
      EF.isPrefix (EF.san (x ++ "_pos")) "Cau_" = false ∧ EF.isPrefix (EF.san (x ++ "_pos")) "Sup_" = false ∧
      EF.isPrefix (EF.san (x ++ "_neg")) "Cau_" = false ∧ EF.isPrefix (EF.san (x ++ "_neg")) "Sup_" = false) ∧
    ((tnf.letNames ++ (EF.negLets tnf).map (· ++ "_pos") ++ (EF.negLets tnf).map (· ++ "_neg")).map EF.san).Nodup ∧
    EF.posUnread tnf = true := by
  unfold EF.negNamesOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hG, hnd⟩, hu⟩ := h
  refine ⟨fun x hx => ?_, hnd, hu⟩
  have := List.all_eq_true.1 hG x hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  exact ⟨h1, h2, h3, h4, h5⟩

end EnfflashVerified
