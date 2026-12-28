/-
  **The names of the formula** (from `NameCheck.nameOk`): the numbering of its variables and
  of its events is injective (`names_var`, `names_ev`), and its events not lets' are plain
  (`plain_num`).
-/
import Proof.Never.Never
import Proof.Static.Facts
import Proof.Front.Pass
import Proof.Front.PullSem
import Efc.NameCheck

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open EnfflashCore.Ext Trace Logic LoadProof

variable {V : Type} [Vals V]

theorem sanInj_spec {xs : List String} (h : NameCheck.sanInj xs = true) {x y : String} (hx : x ∈ xs)
    (hy : y ∈ xs) (e : EF.san x = EF.san y) : x = y := by
  unfold NameCheck.sanInj at h
  have hx' : (x, EF.san x) ∈ xs.eraseDups.map fun x => (x, EF.san x) :=
    List.mem_map_of_mem (List.mem_eraseDups.2 hx)
  have hy' : (y, EF.san y) ∈ xs.eraseDups.map fun x => (x, EF.san x) :=
    List.mem_map_of_mem (List.mem_eraseDups.2 hy)
  have := List.all_eq_true.1 (List.all_eq_true.1 h _ hx') _ hy'
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h | h
  · exact absurd e h
  · exact h

section
variable {sf : Load.St} (hok : LoadProof.Ok sf) {off : String → ℕ} {Xs : List String} {fnOff : String → ℕ}

include hok in
/-- **The numbering of the variables `vs` is injective.** -/
theorem names_var (hvs : sf.nvars + Xs.length < sf.fresh) {vs : List String}
    (hnum : ∀ x ∈ vs, (sf.vars.find (EF.san x)).isSome ∨ EF.san x ∈ Xs) (hsan : NameCheck.sanInj vs = true) :
    Front.VarInj (strNames (mkNames (V := V) sf off Xs fnOff)) {x | x ∈ vs} := by
  intro x hx y hy e
  by_contra hne
  by_cases hs : EF.san y = EF.san x
  · exact hne (sanInj_spec hsan hx hy hs.symm)
  · exact mkNames_var_unique (V := V) (off := off) hok hvs (hnum x hx) hs e.symm

include hok in
/-- **The numbering of the events `es` is injective.** -/
theorem names_ev (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32)
    {D : List String} (hD : ∀ s ∈ D, ∀ s', s' ≠ s → off s' ≠ off s) {es : List String}
    (hnum : ∀ e ∈ es, (sf.numbers.find (EF.san e)).isSome ∨ EF.san e ∈ D) (hsan : NameCheck.sanInj es = true) :
    Front.EvInj (strNames (mkNames (V := V) sf off Xs fnOff)) {e | e ∈ es} := by
  intro x hx y hy e
  by_contra hne
  by_cases hs : EF.san y = EF.san x
  · exact hne (sanInj_spec hsan hx hy hs.symm)
  · exact mkNames_rel_unique (V := V) (Xs := Xs) hok hoff hoffb hD (hnum x hx) hs e.symm
end

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hk in
theorem plain_kind {k : ℕ}
    (hkind : (match l.rels[k]? with | some (.check _) | some (.test ..) => false | _ => true) = true) :
    ∀ kk, kinds[k]? = some kk → (∀ f, kk ≠ .Check f) ∧ ∀ a c, kk ≠ .Test a c := by
  intro kk hkk
  rcases liftRels_get hk k with ⟨-, h2⟩ | ⟨r, kk', h1, h2, h3'⟩
  · rw [h2] at hkk; cases hkk
  rw [h2] at hkk; cases hkk
  rw [h1] at hkind
  cases r with
  | rows w sp =>
    simp only [liftRel, Option.some.injEq] at h3'
    rw [← h3']
    exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | test a c => simp at hkind
  | check f => simp at hkind

include hok hA hp hk in
/-- **A number not of a definition, a test, a check or `_tp` is that of a plain event.** -/
theorem plain_num {p : U32} {k : ℕ} (hpk : p.val = k)
    (hdefs : ∀ d ∈ l.prog.defs, Never.coreDefName d ≠ k)
    (hkind : (match l.rels[k]? with | some (.check _) | some (.test ..) => false | _ => true) = true)
    (htp : l.names[k]? ≠ some "_tp") :
    p ∈ plainEvents (readback S l prog kinds ws tpv) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd e
    have hn := mem_defs_name hd
    rcases defs_back S table hok hA hp hk d hd with ⟨d₀, hd₀, d', hl, h2⟩ | ⟨t, ht, h2⟩
    · rw [h2, defName_back] at hn
      have hn' := Option.some.inj hn
      have := liftDef_name hl
      rw [hn', e, hpk] at this
      exact hdefs d₀ hd₀ this.symm
    · rw [h2, testName_back] at hn
      have hn' := Option.some.inj hn
      obtain ⟨a', -, hka⟩ := testsOf_name ht
      rw [hn', e, hpk] at hka
      exact (plain_kind table hk hkind _ hka).2 _ _ rfl
  · ext r
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hfx
    have hfx' : r ∈ (match kinds[p.val]? with
        | some (.Check f) => S.test f
        | _ => ∅) := hfx
    rw [hpk] at hfx'
    split at hfx'
    · rename_i f hkf
      exact (plain_kind table hk hkind _ hkf).1 f rfl
    · exact hfx'
  · intro n a hfx
    have hn : l.builtins.2.2 = true ∧ l.names[p.val]? = some "_tp" ∧ a = [tpv n] := hfx
    rw [hpk] at hn
    exact htp hn.2.1
end

end EnfflashVerified
