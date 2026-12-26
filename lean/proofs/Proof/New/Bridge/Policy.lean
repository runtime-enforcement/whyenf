/-
  **From a policy to today's formula**: what the compiler checks of a policy (`Efc.Pol.ok`, `Efc.Pol.sized`,
  `Efc.Pol.resugar`) is enough for the bridge (`accepted_iff`, `accepted_trace`), and the assumptions on the functions
  give those of today's theorems (`gen_ok`, `gen_geq63`).
-/
import Proof.New.Bridge.Resugar
import Proof.Named.Tool.Upto
import Proof.New.Bridge.Traces
import Proof.New.Bridge.Example
import Proof.TextFront

namespace EnfflashVerified.Bridge
open Aeneas Aeneas.Std
open Efc.Pol (resugar ok sized arities)

/-- The number of arguments of each function, `0` for names that are no functions. -/
def arityOf (sg : Efc.Sig) (f : String) : ℕ := (arities sg f).getD 0

/-- The new meaning as a meaning of today, for a signature. -/
noncomputable abbrev meaning (M : Meaning) (sg : Efc.Sig) : Gen.Meaning Value := gen M (arityOf sg)

variable {M : Meaning} {sg : Efc.Sig} {E : Finset (String × ℕ)} {φ : MFOTL} {f : Efc.F String Unit}
  {φ' : UFormula (voc M (arityOf sg) E)}

/-- **An accepted policy is today's formula.** -/
theorem accepted_tr (hr : resugar φ = .ok f) (ho : ok (arities sg) φ = true) (hz : sized φ = true)
    (hf : Gen.formula (meaning M sg) E f = some φ') : Tr M (arityOf sg) E φ φ' :=
  Tr.of_ok (fun s n h => by simp [arityOf, h]) (resugar_sh φ hr hf) ho hz

/-- **The two formulas mean the same.** -/
theorem accepted_iff (hr : resugar φ = .ok f) (ho : ok (arities sg) φ = true) (hz : sized φ = true)
    (hf : Gen.formula (meaning M sg) E f = some φ') (hc : φ'.fv = ∅) :
    φ.fv = ∅ ∧ ∀ (σ : Trace) (σ' : Paper.Str (voc M (arityOf sg) E).toSignature), σ'.τ = σ.τ → σ'.D = dbs E σ.D →
      ∀ v w i, φ'.sat σ' w i ↔ φ.sat M σ v i := by
  have h := accepted_tr hr ho hz hf
  have hc' : φ.fv = ∅ := h.fv ▸ hc
  exact ⟨hc', fun σ σ' hτ hD v w i => closed_iff h hc' hτ hD v w i⟩

/-- **A trace that satisfies today's formula satisfies the policy.** -/
theorem accepted_trace (hr : resugar φ = .ok f) (ho : ok (arities sg) φ = true) (hz : sized φ = true)
    (hf : Gen.formula (meaning M sg) E f = some φ') (hc : φ'.fv = ∅) {σ : Paper.Trace (voc M (arityOf sg) E).toSignature}
    (hσ : σ.length = ⊤) (hD : ∀ i, ∀ ev ∈ σ.D i, FitsEv ev) (hs : ∀ i, φ'.satTr σ Paper.Val.empty i) :
    φ.fv = ∅ ∧ ∀ v i, φ.sat M (ofTrace σ hσ) v i :=
  have h := accepted_tr hr ho hz hf
  have hc' : φ.fv = ∅ := h.fv ▸ hc
  ⟨hc', sat_ofTrace h hc' hσ hD hs⟩

/-! ## The functions -/

theorem of_int {n : ℕ} (h : n < 2 ^ 63) : ∃ i : I64, (Vals.of (.int n) : Value) = .Int i ∧ i.val = n :=
  ⟨New.i64 n, rfl, New.i64_val ⟨by omega, by exact_mod_cast h⟩⟩

theorem of_one : (Vals.of (.int 1) : Value) = .Int 1#i64 := by
  show enfflash_core.value.Value.Int (New.i64 1) = _
  congr 1

theorem gen_geq63 (hM : M.Ok) : (meaning M sg).Geq63 := by
  intro a b ha hb h
  obtain ⟨i, hi, hi'⟩ := of_int ha
  obtain ⟨j, hj, hj'⟩ := of_int hb
  rw [hi, hj, of_one] at h
  have := hM.geq i j (by omega) (by omega) h
  omega

/-- No strict function is without arguments, if the compiler accepts a policy (its check in `Fragment.lean`). -/
def StrictArgs (sg : Efc.Sig) : Prop := ∀ g fn, sg.find? g = some (.func fn) → fn.strict = true → fn.arity ≠ 0

/-- There are finitely many values, so any order will do for the strict functions. -/
theorem gen_ok (hM : M.Ok) (hs : StrictArgs sg) : (meaning M sg).Ok sg where
  arity g fn h := by simp [gen, arityOf, arities, h]
  eq x y := by rw [of_one]; exact hM.eq x y
  strict := by
    have := finite_value
    refine ⟨fun _ _ => True, fun _ _ _ _ _ => trivial, fun d => Set.toFinite _, fun g fn h h' args hl => ?_⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (l := args) (by have := hs g fn h h'; omega)
    exact ⟨a, ha, trivial⟩

/-- What the checks of the compiler (`Fragment.checks`) give for the signature. -/
structure SigFacts (sg : Efc.Sig) : Prop where
  strict : StrictArgs sg
  builtin : Efc.Sizes.builtinEvents sg = true
  outTp : ∀ p, sg.find? "_tp" ≠ some (.pred p)

theorem sigFacts {py fs} {c : Efc.Core.Compiled} (h : Efc.Compiles py fs sg f c) : SigFacts sg := by
  obtain ⟨t, o, h⟩ := h
  unfold Efc.compileWith at h
  split at h
  · cases h
  rename_i f0 nf hf
  cases t with
  | error e => cases h
  | ok t =>
    replace h : (do let o ← Efc.verifiedBuild fs sg f f0 py t; let c ← Efc.Encode.checked sg o.l; pure (o, c)) = Except.ok (o, c) := h
    obtain ⟨o', hb, -⟩ := ok_bind.1 h
    have hin := (verifiedBuild_parts hb).2.2.2.2.1
    unfold Efc.Fragment.inFragment at hin
    split at hin
    · simp only [Efc.Fragment.checks, List.all_cons, Bool.and_eq_true] at hin
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htp, -, hown, h1, -, -, -, -, -, hbuiltins, -⟩ := hin
      refine ⟨?_, ?_, ?_⟩
      · intro g fn hg hs h0
        obtain ⟨⟨k, e⟩, hk, rfl⟩ := Option.map_eq_some_iff.1 hg
        have := List.all_eq_true.1 h1 _ (List.mem_of_find?_eq_some hk)
        simp [hs, h0] at this
      · unfold Efc.Sizes.builtinsOk at hbuiltins
        simp only [Bool.and_eq_true] at hbuiltins
        exact hbuiltins.1.2
      · intro p hp
        unfold Efc.RunCheck.tpOk at htp
        split at htp
        swap; · cases htp
        rename_i k hk
        simp only [Bool.and_eq_true, beq_iff_eq] at htp
        unfold Efc.Arity.ownOk Efc.Arity.ownOkD at hown
        have h2 := List.all_eq_true.1 hown k (by
          unfold Efc.Arity.ownNumsD
          refine List.mem_append_right _ (List.mem_singleton.2 ?_)
          simp [Efc.Arity.numOfF, hk])
        simp [htp.1.2, Efc.Arity.isEvent, hp] at h2
    · cases hin

end EnfflashVerified.Bridge
#print axioms EnfflashVerified.Bridge.accepted_iff
#print axioms EnfflashVerified.Bridge.accepted_trace
#print axioms EnfflashVerified.Bridge.gen_ok
#print axioms EnfflashVerified.Bridge.gen_geq63
#print axioms EnfflashVerified.Bridge.sigFacts
