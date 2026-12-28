/-
  **The compiler's numbering means what `NamesOk` says** (`namesOk_of`): from the loader's
  invariant, the static and name checks and the checks `Arity.fnOk` and `Arity.usesOk`.
-/
import Proof.SemOf
import Proof.Names.Names
import Proof.Static.Facts
import Proof.Front.Chain
import Proof.Named.LetArity

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore StaticFacts LoadProof

/-- The parts of `usesOk`. -/
structure UsesParts (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : Prop where
  names : o.l.names = o.sf.names.toList
  ops : o.l.operators.length < 2 ^ 32
  fn : ∀ f, Use.fn f ∈ F.uses f0 → (Arity.sigArity sg f).isSome
  agg : ∀ op, Use.agg op ∈ F.uses f0 → .builtin (EF.aggOpOf op) ∈ o.l.operators ∧
    Arity.opOf o.l (.builtin (EF.aggOpOf op)) = (1, 1)
  top : ∀ op n m, Use.top op n m ∈ F.uses f0 → .python op ∈ o.l.operators ∧ Arity.opOf o.l (.python op) = (n, m)

theorem usesParts {sg : Sig} {f0 : TyFormula} {o : Fragment.Out} (h : Arity.usesOk sg f0 o.sf o.l = true) :
    UsesParts sg f0 o := by
  unfold Arity.usesOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, ho⟩, hu⟩ := h
  refine ⟨hn, ho, fun f hf => by simpa using hu _ hf, fun op hop => ?_, fun op n m hop => ?_⟩
  · have := hu _ hop; simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at this; exact this
  · have := hu _ hop; simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at this; exact this

theorem sigArity_some {sg : Sig} {f : String} {a : ℕ} (h : Arity.sigArity sg f = some a) :
    ∃ fn : Func, sg.find? f = some (.func fn) ∧ fn.arity = a := by
  unfold Arity.sigArity at h
  split at h
  · rename_i fn hfn; exact ⟨fn, hfn, by simpa using h⟩
  · cases h

/-- From `namesApart`: a name of the table has the number of its place. -/
theorem find_of_names {sf : Load.St} (h : Arity.namesApart sf = true) {p : ℕ} {n : String}
    (hp : sf.names[p]? = some n) : sf.numbers.find n = some p := by
  unfold Arity.namesApart at h
  rw [List.all_eq_true] at h
  have hm : (n, p) ∈ sf.names.toList.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hp
  simpa using h _ hm

section
variable {V : Type} [Vals V] {sg : Sig} {f0 : TyFormula} {o : Fragment.Out} {I : Interp V} {fs : Bool} {tnf : Enf.TNFormula}

/-- **`NamesOk` of the compiler's numbering.** -/
theorem namesOk_of (hoksf : LoadProof.Ok o.sf)
    (hstatic : StaticCheck.staticOk o.sf o.l o.pg sg o.tnf' o.lf f0 fs = true)
    (hnameOk : NameCheck.nameOk o.sf o.l sg o.pg o.lf f0 tnf o.tnf' (frontNames false f0 (sg.usedNames f0)) fs = true)
    (hP : FnParts sg f0 o) (hU : UsesParts sg f0 o) (hA : Arity.namesApart o.sf = true)
    (harity : Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf = true) (hletAr : Sizes.letArity sg f0 o.sf o.l o.pg o.tnf' o.lf = true) :
    NamesOk sg f0 o I (strNames (fragNames (V := V) sg f0 o) o.l.operators) := by
  obtain ⟨-, -, h3, h4, h5, -, -, -, -, h10, -⟩ := static_facts hstatic
  simp only [NameCheck.nameOk, Bool.and_eq_true] at hnameOk
  obtain ⟨⟨⟨⟨hsan1, hsan2⟩, hnum⟩, -⟩, -⟩ := hnameOk
  have hev : Front.EvInj (strNames (fragNames (V := V) sg f0 o) o.l.operators)
      {e | e ∈ (frontNames false f0 (sg.usedNames f0)).2 ++ (EF.letPols tnf).map (·.1)} :=
    names_ev hoksf h3 h4 h10 (fun e he => by
      have := List.all_eq_true.1 hnum e he
      simp only [Bool.or_eq_true, List.contains_iff_mem] at this
      exact this) hsan2
  have hvar : Front.VarInj (strNames (fragNames (V := V) sg f0 o) o.l.operators) {x | x ∈ (frontNames false f0 (sg.usedNames f0)).1} :=
    names_var hoksf h5 (fun x hx => mem_ys (mem_cand_front hx)) hsan1
  have hevm : ∀ e ∈ fNames f0, e ∈ (frontNames false f0 (sg.usedNames f0)).2 ++ (EF.letPols tnf).map (·.1) := fun e he =>
    List.mem_append_left _ (by simp only [frontNames, Front.mem_nubSort, List.mem_append]; exact Or.inr he)
  refine ⟨fun e he e' he' h => hev e (hevm e he) e' (hevm e' he') h, fun e he n hn => ?_, fun e he p hp => ?_,
    fun x hx y hy h => hvar x.1 ?_ y.1 ?_ h, fun f hf => ?_, fun op hop => ?_, fun op n m hop => ?_,
    fun d => rfl, let_arity I harity hletAr o.l.operators⟩
  · -- the name of an event's number
    show n = EF.san e
    change o.l.names[(toU32 (numOfF o.sf.numbers.find (StaticCheck.staticOff o.sf sg o.tnf' o.pg f0) (EF.san e))).val]? = some n at hn
    rw [hU.names] at hn
    unfold numOfF at hn
    cases hk : o.sf.numbers.find (EF.san e) with
    | some p =>
      simp only [hk] at hn
      have hp := num_lt hoksf hk
      have hb : o.sf.names.size < 2 ^ 32 := lt_of_le_of_lt (h3 "") (h4 "")
      rw [toU32_val (by omega), Array.getElem?_toList] at hn
      rw [hoksf.numName _ _ hk] at hn
      exact (Option.some.inj hn).symm
    | none =>
      simp only [hk] at hn
      rw [toU32_val (h4 _), Array.getElem?_toList, Array.getElem?_eq_none (h3 _)] at hn
      cases hn
  · -- the number of an event's name
    rw [hU.names, Array.getElem?_toList] at hp
    have hk := find_of_names hA hp
    have hp' := num_lt hoksf hk
    have hb : o.sf.names.size < 2 ^ 32 := lt_of_le_of_lt (h3 "") (h4 "")
    change (toU32 (numOfF o.sf.numbers.find (StaticCheck.staticOff o.sf sg o.tnf' o.pg f0) (EF.san e))).val = p
    unfold numOfF; simp only [hk]; exact toU32_val (by omega)
  · simp only [Set.mem_setOf_eq, frontNames, Front.mem_nubSort, List.mem_append]
    exact Or.inr (List.mem_map_of_mem hx)
  · simp only [Set.mem_setOf_eq, frontNames, Front.mem_nubSort, List.mem_append]
    exact Or.inr (List.mem_map_of_mem hy)
  · -- functions
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hU.fn f hf)
    obtain ⟨fn, hfn, rfl⟩ := sigArity_some ha
    have hg := (mem_sigFuns hfn).1
    have hq := sig_claim (f0 := f0) (o := o) hg ha
    have hk := hP.lt _ hq
    refine ⟨fn, hfn, ?_, fun a => ?_⟩
    · show Arity.fnOf sg f0 o.sf o.l (toU32 (Arity.fnNum sg o.sf f)).val = fn.arity
      rw [toU32_val hk]; exact hP.fn hq
    · show I.fn (Arity.fnName sg o.sf (toU32 (Arity.fnNum sg o.sf f)).val) a = _
      rw [toU32_val hk, fnName_fnNum hg]
  · -- aggregations
    obtain ⟨hm, har⟩ := hU.agg op hop
    have hlt := List.idxOf_lt_length_of_mem hm
    have hv : (aggNum o.l.operators op).val = o.l.operators.idxOf (.builtin (EF.aggOpOf op)) :=
      toU32_val (by have := hU.ops; omega)
    have hget : o.l.operators[(aggNum o.l.operators op).val]? = some (.builtin (EF.aggOpOf op)) := by
      rw [hv]; exact List.getElem?_idxOf hm
    refine ⟨hget, ?_⟩
    show opArity o.l o.l.operators[(aggNum o.l.operators op).val]? = _
    rw [hget]; exact har
  · -- table operators
    obtain ⟨hm, har⟩ := hU.top op n m hop
    have hlt := List.idxOf_lt_length_of_mem hm
    have hv : (topNum o.l.operators op).val = o.l.operators.idxOf (.python op) :=
      toU32_val (by have := hU.ops; omega)
    have hget : o.l.operators[(topNum o.l.operators op).val]? = some (.python op) := by
      rw [hv]; exact List.getElem?_idxOf hm
    refine ⟨hget, ?_⟩
    show opArity o.l o.l.operators[(topNum o.l.operators op).val]? = _
    rw [hget]; exact har

end

end EnfflashVerified
