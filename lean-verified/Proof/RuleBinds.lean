/-
  A rule read back binds the variables of its arguments (`rule_binds_back`), when the
  compiler's program passes `Efc.Check.ruleBinds`: its trigger binds a set `V` (`Mean.ABinds`)
  that has the variables of its arguments.
-/
import Proof.Binds
import Proof.Clauses

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable (S : Sem V)

theorem argNums_eq : ∀ xs : List Efc.Core.Arg, Efc.Load.argNums xs = Efc.Check.argVars xs
  | [] => rfl
  | .var _ :: xs => by simp only [Efc.Load.argNums, Efc.Check.argVars, argNums_eq xs]
  | .val _ :: xs => by simp only [Efc.Load.argNums, Efc.Check.argVars, argNums_eq xs]

theorem atomNums_eq (k : List Efc.Core.Atom) : k.flatMap Efc.Load.atomNums = k.flatMap Efc.Check.atomVars := by
  congr 1; funext a; cases a <;> simp [Efc.Load.atomNums, Efc.Check.atomVars, argNums_eq]

theorem rule_binds_back {r₀ : Efc.Core.Rule} {c' : eval.Clause V} (hc : liftClause r₀.trigger = some c')
    (hconj : Efc.Check.conjOk r₀.trigger = true) (hb : Efc.Check.ruleBinds r₀ = true)
    {ets : eval.Terms V} (hts : liftTerms r₀.args = some ets) :
    ∃ Vs : Set U32, Mean.ABinds (clauseBack S c') Vs ∧ Paper.Term.varsList (Terms.abs S ets) ⊆ Vs ∧
      ∀ n ∈ Efc.Load.firstNums r₀.trigger, ∀ x, u32 n = some x → x ∈ Vs := by
  have hconj' := conjOk_lift hc hconj
  unfold Efc.Check.ruleBinds at hb
  split at hb
  · rename_i hg
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb
    obtain ⟨hf, ha⟩ := hb
    rcases clauseBack_eq S hconj' with ⟨-, he⟩ | ⟨π, he, hπ⟩
    · refine ⟨_, by rw [he]; exact rfl, fun x hx => ?_, fun n hn => ?_⟩
      · obtain ⟨n, hn, -⟩ := terms_vars S hts x hx
        rw [ha] at hn; cases hn
      · simp [Efc.Load.firstNums, hg] at hn
    · exfalso
      have hgv := (liftClause_some hc).1
      rw [hg] at hgv
      have hnil : c'.guards.val = [] := List.forall₂_nil_left_iff.1 hgv
      rw [hnil] at hπ
      have := congrArg List.length hπ
      simp [Paper.NList.toList] at this
  · rename_i k ks hg
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hb
    obtain ⟨⟨hx, hbc⟩, ha⟩ := hb
    refine ⟨_, abinds_back S hc hconj' (by rw [hg]; simp) hx hbc, fun x hx' => ?_, fun n hn x hx => ?_⟩
    · obtain ⟨n, hn, hu⟩ := terms_vars S hts x hx'
      exact ⟨n, ha n hn, hu⟩
    · simp only [Efc.Load.firstNums, hg] at hn
      exact ⟨n, by rwa [atomNums_eq] at hn, hx⟩

section
variable {Voc : Paper.Vocabulary}

theorem evalList_length {v : Paper.Val Voc} : ∀ {ts : List (Paper.Term Voc)} {ds : List Voc.𝔻},
    Paper.Term.evalList v ts = some ds → ds.length = ts.length
  | [], ds, h => by simp [Paper.Term.evalList] at h; subst h; rfl
  | t :: ts, ds, h => by
    simp only [Paper.Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, -, ds', hds, rfl⟩ := h
    simp [evalList_length hds]

mutual
/-- Every application in a term has the arity of its function. -/
def TermArity : Paper.Term Voc → Prop
  | .var _ | .const _ => True
  | .app f ts => ts.length = Voc.ιF f ∧ TermsArity ts
def TermsArity : List (Paper.Term Voc) → Prop
  | [] => True
  | t :: ts => TermArity t ∧ TermsArity ts
end

mutual
theorem eval_isSome {v : Paper.Val Voc} : ∀ {t : Paper.Term Voc}, TermArity t →
    (∀ x ∈ Paper.Term.vars t, (v x).isSome) → (Paper.Term.eval v t).isSome
  | .var x, _, h => by simpa [Paper.Term.eval] using h x (by simp [Paper.Term.vars])
  | .const c, _, _ => rfl
  | .app f ts, ⟨hl, ha⟩, h => by
    obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 (evalList_isSome ha fun x hx => h x hx)
    have hlen : ds.length = ts.length := evalList_length hds
    simp only [Paper.Term.eval, hds, Option.bind_eq_bind, Option.bind_some, Paper.toVec,
      hlen, hl, _root_.dite_true, Option.pure_def]
    rfl
theorem evalList_isSome {v : Paper.Val Voc} : ∀ {ts : List (Paper.Term Voc)}, TermsArity ts →
    (∀ x ∈ Paper.Term.varsList ts, (v x).isSome) → (Paper.Term.evalList v ts).isSome
  | [], _, _ => rfl
  | t :: ts, ⟨h1, h2⟩, h => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (eval_isSome h1 fun x hx => h x (.inl hx))
    obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 (evalList_isSome h2 fun x hx => h x (.inr hx))
    simp [Paper.Term.evalList, hd, hds]
end

end

end EnfflashVerified
