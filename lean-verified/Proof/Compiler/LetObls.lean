/-
  What the compiler's checks on the lets' obligations say: an obligation that an effect raises
  has a recipe of its sign with one part (`oblRecipesOk_spec`), whose body is its let's or under
  `once [0, b]` of it (`recipeBodiesOk_spec`); the lets' clauses have no held excuse
  (`letsHeldFree_spec`); each recipe's clauses are among the rebuilt ones (`rebuild_mem`).
-/
import Proof.Compiler.Top
import Proof.Logic.OblList

namespace EnfflashVerified
open Efc

theorem oblRecipesOk_spec {tnf : Enf.TNFormula} (h : EF.oblRecipesOk tnf = true) {c : Enf.Clause}
    (hc : c ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ c.effects) {n : String}
    (hn : EF.effRuleName? e = some n) {x : String} (hx : x ∈ tnf.letNames) (b : Bool)
    (hs : EF.san n = EF.san ((if b then "Cau_" else "Sup_") ++ x)) :
    (x, !b) ∈ EF.letPols tnf ∧ ∃ r dr p, (r, dr) ∈ tnf.letChecks ∧ r.name = x ∧ r.parts = [p] ∧
      r.extra = none ∧ Enftype.isCausable p.t = b := by
  unfold EF.oblRecipesOk at h
  simp only [List.all_eq_true] at h
  have h1 := h c hc e he
  rw [hn] at h1
  simp only [List.all_eq_true] at h1
  have h2 := h1 x hx b (by cases b <;> simp)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, List.any_eq_true,
    List.contains_iff_mem] at h2
  rcases h2 with h2 | ⟨hp, ⟨⟨r, dr⟩, hrd, hm⟩⟩
  · exact absurd hs h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hname, hm⟩ := hm
    refine ⟨hp, r, dr, ?_⟩
    split at hm
    · rename_i p hpp hex
      exact ⟨p, hrd, hname, hpp, hex, by simpa using hm⟩
    · cases hm

theorem recipeBodiesOk_spec {tnf : Enf.TNFormula} (h : EF.recipeBodiesOk tnf = true)
    {c : Span × Bool × List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some (c, m, f, d)) {r : Enf.LetRecipe} {dr : Enf.Deriv}
    (hrd : (r, dr) ∈ tnf.letChecks) {p : Enf.LetPart} (hp : r.parts = [p]) :
    ∃ ld, AMap.find m r.name = some ld ∧ r.args = ld.args ∧ p.body.plain = true ∧
      (F.beq p.body ld.body = true ∨ ∃ i g, ld.body.form = .once i g ∧ F.beq g p.body = true ∧
        Enf.Interval.left i = .second 0) := by
  unfold EF.recipeBodiesOk at h
  rw [hmr] at h
  simp only [List.all_eq_true] at h
  have h1 := h (r, dr) hrd
  simp only [hp] at h1
  cases hf : AMap.find m r.name with
  | none => rw [hf] at h1; cases h1
  | some ld =>
    rw [hf] at h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨ha, hpl⟩, hb⟩ := h1
    refine ⟨ld, rfl, ha, hpl, ?_⟩
    rcases hb with hb | hb
    · exact .inl hb
    · right
      split at hb
      · rename_i i g hform
        simp only [Bool.and_eq_true] at hb
        obtain ⟨hg, hi⟩ := hb
        refine ⟨i, g, hform, hg, ?_⟩
        split at hi
        · rename_i hl; exact hl
        · cases hi
      · cases hb

theorem letsHeldFree_spec {tnf : Enf.TNFormula} (h : EF.letsHeldFree tnf = true) {c : Enf.Clause}
    (hc : c ∈ tnf.clauses.drop tnf.mainCount) {e : Enf.Effect} (he : e ∈ c.effects) :
    EF.Effect.held e = none := by
  unfold EF.letsHeldFree at h
  simp only [List.all_eq_true, Option.isNone_iff_eq_none] at h
  exact h c hc e he

/-- The clauses `rebuildLet` makes for a recipe of `checks` are among those of all recipes. -/
theorem rebuild_mem {sg : Sig} : ∀ {checks : List (Enf.LetRecipe × Enf.Deriv)} {lcs : List (List Enf.Clause)},
    checks.mapM (fun (r, d) => Enf.rebuildLet sg r d) = some lcs →
    ∀ {r : Enf.LetRecipe} {d : Enf.Deriv}, (r, d) ∈ checks →
      ∃ cs, Enf.rebuildLet sg r d = some cs ∧ ∀ cl ∈ cs, cl ∈ lcs.flatten.reverse
  | [], _, _, _, _, h => by cases h
  | (r0, d0) :: xs, lcs, h, r, d, hm => by
    simp only [List.mapM_cons] at h
    cases h0 : Enf.rebuildLet sg r0 d0 with
    | none => simp [h0] at h
    | some c0 =>
    cases hrest : List.mapM (fun x => Enf.rebuildLet sg x.1 x.2) xs with
    | none => simp [h0, hrest] at h
    | some rest =>
    simp only [h0, hrest, Option.bind_some, Option.pure_def, Option.some.injEq, bind, pure] at h
    subst h
    rcases List.mem_cons.1 hm with he | hm
    · cases he
      exact ⟨c0, h0, fun cl hcl => by simp [hcl]⟩
    · obtain ⟨cs, hcs, hin⟩ := rebuild_mem hrest hm
      exact ⟨cs, hcs, fun cl hcl => by
        have := hin cl hcl
        simp only [List.mem_reverse, List.mem_flatten] at this ⊢
        obtain ⟨l, hl, hcl'⟩ := this
        exact ⟨l, List.mem_cons_of_mem _ hl, hcl'⟩⟩

end EnfflashVerified
