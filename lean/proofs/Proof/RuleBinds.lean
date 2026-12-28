/-
  A rule read back binds the variables of its arguments (`rule_binds_back`), when the
  compiler's program passes `Efc.Check.ruleBinds`: its trigger binds a set `V` (`Mean.ABinds`)
  that has the variables of its arguments.
-/
import Proof.Binds
import Proof.Clauses
import Spec.Env

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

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
    ∃ Vs : Set U32, Mean.ABinds (clauseBack S c') Vs ∧ Draft.Term.varsList (Terms.abs S ets) ⊆ Vs ∧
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
      simp [Draft.NList.toList] at this
  · rename_i k ks hg
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hb
    obtain ⟨⟨hx, hbc⟩, ha⟩ := hb
    refine ⟨_, abinds_back S hc hconj' (by rw [hg]; simp) hx hbc, fun x hx' => ?_, fun n hn x hx => ?_⟩
    · obtain ⟨n, hn, hu⟩ := terms_vars S hts x hx'
      exact ⟨n, ha n hn, hu⟩
    · simp only [Efc.Load.firstNums, hg] at hn
      exact ⟨n, by rwa [atomNums_eq] at hn, hx⟩

/-- Terms whose variables all have values have values. -/
theorem evalList_isSome {Voc : Draft.Vocabulary} {v : Draft.Val Voc} {ts : List (Draft.Term Voc.toNames)}
    (h : ∀ x ∈ Draft.Term.varsList ts, (v x).isSome) : (Draft.evalList? v ts).isSome := by
  have h' : ∀ t ∈ ts, t.vars Voc ⊆ v.dom := fun t ht x hx => h x ⟨t, ht, hx⟩
  rw [evalList?_eq, if_pos h']; rfl

end EnfflashVerified
