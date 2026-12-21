/-
  C2, assembly: the definitions of the loaded program mean the formulas of the compiler's lets.
-/
import Proof.Compiler.Kinds
import Proof.Compiler.Ext
import Proof.Compiler.CmpOk
import Proof.Compiler.LoadProg

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std

/-- **The parameters of a plain let are arguments of the compiler's let, apart from the fresh
    variables.** -/
theorem snow_params_apart {args : List (Efc.TVar × Option Efc.Ty)} {d : EF.LetDef}
    (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hp : d.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) :
    ∀ p ∈ d.params.map (·.1), ∃ x, (∃ t, (x, t) ∈ args) ∧ Apart x ∧ p = EF.san x.1 := by
  intro p hpm
  rw [hp] at hpm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
  have h1 : (!EF.isPrefix (EF.san a.1.1) "_ep") = true := List.all_eq_true.1 hpa a ha
  exact ⟨a.1, ⟨a.2, ha⟩, apart_of_check h1, rfl⟩

/-- **The extended structure is the engine's on the names its clauses mention**: those
    are kept where they come from the original items (`refsKept`), and no dropped let shares a
    number with them or with a comparison. -/
theorem sameAt_ext {S : EnfflashCore.Sem V} {M : EFNames V} {kept orig Nm : List String}
    {its : List EF.Item} {σP σA : Str S.voc.toSignature} (hspec : ExtSpec (M := M) kept σP σA its)
    (hinj : ∀ n ∈ Nm, ∀ m ∈ Nm, M.rel n = M.rel m → n = m) (hcmp : ∀ n ∈ Nm, ∀ op, M.rel n ≠ M.cmp op)
    (hdrop : ∀ a, Dropped kept its a → a.name ∈ Nm ∧ a.name ∈ orig)
    {ns : List String} (hns : ∀ n ∈ ns, n ∈ Nm ∧ (n ∈ orig → n ∈ kept)) (i : ℕ) :
    SameAt M σA σP i ns := by
  intro ev hev
  refine hspec.1 i ev fun a ha he => ?_
  obtain ⟨haN, hao⟩ := hdrop a ha
  rcases hev with ⟨n, hn, hen⟩ | ⟨op, hop⟩
  · obtain ⟨hnN, hk⟩ := hns n hn
    have : n = a.name := hinj n hnN a.name haN (hen.symm.trans he)
    subst this
    exact ha.2 (hk hao)
  · exact hcmp a.name haN op (he.symm.trans hop)

/-- What `refsKept` checks: a name that a clause of the program mentions and that is among
    `orig` is that of an item of the program. -/
theorem refsKept_items {orig : List String} {p : EF.Program} (h : EF.refsKept orig p = true)
    {it : EF.Item} (hit : it ∈ p.items) {c : EF.EClause} (hc : c ∈ it.clauses) {n : String}
    (hn : n ∈ EF.clauseNames c) (ho : n ∈ orig) : n ∈ p.items.map EF.Item.defName := by
  simp only [EF.refsKept, Bool.and_eq_true, List.all_eq_true, Function.comp_apply] at h
  have := h.1 it hit c hc n hn
  have ho' : orig.contains n = true := List.contains_iff_mem.2 ho
  rw [ho'] at this
  simpa using this

end EnfflashVerified
