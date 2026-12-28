/-
  The triggers of a let's clauses: those of its body's replayed clauses with the let's request
  put first in each conjunction of guards (`addG`, as `typeLetAuxSols` does). Where the request
  and the body's trigger hold, so does the guarded one (`guarded_trigger`).
-/
import Proof.Compiler.FilterLet
import Proof.Logic.Lets

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} [Vals V]

/-- The trigger `t` with `g` first in each conjunction of guards (`typeLetAuxSols`). -/
def addG (g : Enf.TF) (t : Enf.Trigger) : Enf.Trigger :=
  { guards := if t.guards.isEmpty then [[g]] else t.guards.map (g :: ·), filter := t.filter }

variable {S : EnfflashCore.Sem V} {N : Names Efc.TVar V} {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}

theorem conj_sat_inv : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, conj N fs = some φ → φ.sat σ v i →
    ∀ f ∈ fs, ∃ ψ, formula N f = some ψ ∧ ψ.sat σ v i
  | [], _, _, _, f, hf => by cases hf
  | [g], φ, h, hs, f, hf => by
    rw [List.mem_singleton.1 hf]; simp only [conj] at h; exact ⟨φ, h, hs⟩
  | g :: g' :: fs, φ, h, hs, f, hf => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨a, ha, hs.1⟩
    · exact conj_sat_inv (g' :: fs) hb hs.2 f hf

theorem disj_sat_inv : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, disj N fs = some φ → φ.sat σ v i →
    ∃ f ∈ fs, ∃ ψ, formula N f = some ψ ∧ ψ.sat σ v i
  | [], φ, h, hs => by
    simp only [disj, Option.some.injEq] at h; subst h; simp [UFormula.bot, Draft.Formula.sat] at hs
  | [g], φ, h, hs => by simp only [disj] at h; exact ⟨g, .head _, φ, h, hs⟩
  | g :: g' :: fs, φ, h, hs => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [UFormula.or, Draft.Formula.sat, not_and, not_not] at hs
    by_cases hsa : a.sat σ v i
    · exact ⟨g, .head _, a, ha, hsa⟩
    · obtain ⟨f, hf, ψ, hψ, h'⟩ := disj_sat_inv (g' :: fs) hb (hs hsa)
      exact ⟨f, .tail _ hf, ψ, hψ, h'⟩

theorem conj_defined_inv : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, conj N fs = some φ →
    ∀ f ∈ fs, (formula (S := S) N f).isSome
  | [], _, _, f, hf => by cases hf
  | [g], φ, h, f, hf => by rw [List.mem_singleton.1 hf]; simp only [conj] at h; simp [h]
  | g :: g' :: fs, φ, h, f, hf => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · simp [ha]
    · exact conj_defined_inv (g' :: fs) hb f hf

theorem conj_defined : ∀ (fs : List Efc.Enf.TF), (∀ f ∈ fs, (formula (S := S) N f).isSome) →
    (conj (S := S) N fs).isSome
  | [], _ => rfl
  | [g], h => by simpa [conj] using h g (.head _)
  | g :: g' :: fs, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h g (.head _))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (conj_defined (g' :: fs) fun f hf => h f (.tail _ hf))
    simp [conj, ha, hb]

theorem disj_defined' : ∀ (fs : List Efc.Enf.TF), (∀ f ∈ fs, (formula (S := S) N f).isSome) →
    (disj (S := S) N fs).isSome
  | [], _ => rfl
  | [g], h => by simpa [disj] using h g (.head _)
  | g :: g' :: fs, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h g (.head _))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (disj_defined' (g' :: fs) fun f hf => h f (.tail _ hf))
    simp [disj, ha, hb]

theorem formula_and (fs : List Efc.Enf.TF) :
    formula (S := S) N (Enf.mkF (.and .N fs)) = conj N fs := by
  simp [Enf.mkF, formula, form]

/-- **Where the request and the body's trigger hold, the guarded trigger does.** -/
theorem guarded_trigger {g : Enf.TF} {γ : UFormula S.voc} (hg : formula N g = some γ) {t0 : Enf.Trigger}
    {τ0 : UFormula S.voc} (h0 : formula N (EF.triggerFormula t0) = some τ0) :
    ∃ τ, formula N (EF.triggerFormula (addG g t0)) = some τ ∧
      ∀ (σ : Draft.Str S.voc) w i, γ.sat σ w i → τ0.sat σ w i → τ.sat σ w i := by
  cases hgs : t0.guards with
  | nil =>
    have hf0 : EF.triggerFormula t0 = t0.filter := by simp [EF.triggerFormula, hgs]
    rw [hf0] at h0
    refine ⟨.and γ τ0, ?_, fun σ w i h1 h2 => ⟨h1, h2⟩⟩
    simp [EF.triggerFormula, addG, hgs, Enf.mkF, formula, form, conj, disj, hg, h0]
  | cons fs0 gs =>
    have hf0 : EF.triggerFormula t0 = Enf.mkF (.and .N [Enf.mkF (.or .N ((fs0 :: gs).map fun fs =>
        Enf.mkF (.and .N fs))), t0.filter]) := by simp [EF.triggerFormula, hgs]
    rw [hf0] at h0
    simp only [Enf.mkF, formula, form, conj, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h0
    obtain ⟨δ0, hδ0, φF, hφF, rfl⟩ := h0
    -- the guarded disjunction is defined
    have hdef : ∀ f ∈ (fs0 :: gs).map (fun fs => Enf.mkF (.and .N (g :: fs))),
        (formula (S := S) N f).isSome := by
      intro f hf
      obtain ⟨fs, hfs, rfl⟩ := List.mem_map.1 hf
      rw [formula_and]
      refine conj_defined _ fun f' hf' => ?_
      rcases List.mem_cons.1 hf' with rfl | hf'
      · simp [hg]
      · have hd := disj_defined (S := S) (N := N) _ hδ0 (Enf.mkF (.and .N fs)) (List.mem_map_of_mem hfs)
        rw [formula_and] at hd
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hd
        exact conj_defined_inv fs hc f' hf'
    obtain ⟨δ1, hδ1⟩ := Option.isSome_iff_exists.1 (disj_defined' _ hdef)
    refine ⟨.and δ1 φF, ?_, fun σ w i h1 h2 => ⟨?_, h2.2⟩⟩
    · have hgs' : (addG g t0).guards = (fs0 :: gs).map (g :: ·) := by simp [addG, hgs]
      simp only [EF.triggerFormula, hgs', List.map_cons, List.map_map]
      simp only [Enf.mkF, formula, form, conj, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq]
      refine ⟨δ1, ?_, φF, by simpa [addG] using hφF, rfl⟩
      simpa [Function.comp_def, Enf.mkF] using hδ1
    · obtain ⟨f, hf, ψ, hψ, hψs⟩ := disj_sat_inv (S := S) (N := N) _ hδ0 h2.1
      obtain ⟨fs, hfs, rfl⟩ := List.mem_map.1 hf
      simp only [formula, form] at hψ
      have hall := conj_sat_inv fs hψ hψs
      obtain ⟨ψ', hψ'⟩ := Option.isSome_iff_exists.1 (hdef _ (List.mem_map_of_mem hfs))
      refine disj_sat_mem _ hδ1 _ (List.mem_map_of_mem hfs) ψ' hψ' ?_
      rw [formula_and] at hψ'
      refine conj_sat_all (g :: fs) hψ' fun f' hf' => ?_
      rcases List.mem_cons.1 hf' with rfl | hf'
      · exact ⟨γ, hg, h1⟩
      · exact hall f' hf'

end EnfflashVerified

namespace EnfflashVerified
open Efc

theorem mem_fNamesL {ν ι : Type} : ∀ {fs : List (F ν ι)} {n : String},
    n ∈ fNamesL fs ↔ ∃ f ∈ fs, n ∈ fNames f
  | [], n => by simp [fNamesL]
  | f :: fs, n => by
    simp only [fNamesL, List.mem_append, mem_fNamesL, List.mem_cons]
    constructor
    · rintro (h | ⟨f', hf', h⟩)
      · exact ⟨f, .inl rfl, h⟩
      · exact ⟨f', .inr hf', h⟩
    · rintro ⟨f', rfl | hf', h⟩
      · exact .inl h
      · exact .inr ⟨f', hf', h⟩

/-- The names of a trigger's formula are those of its filter and guards. -/
theorem trigger_names {t : Enf.Trigger} {n : String} (h : n ∈ fNames (EF.triggerFormula t)) :
    n ∈ fNames t.filter ∨ ∃ fs ∈ t.guards, ∃ f ∈ fs, n ∈ fNames f := by
  unfold EF.triggerFormula at h
  split at h
  · exact .inl h
  · simp only [Enf.mkF, fNames, formNames, fNamesL, List.append_nil, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨f, hf, hn⟩ := mem_fNamesL.1 h
      obtain ⟨fs, hfs, rfl⟩ := List.mem_map.1 hf
      simp only [fNames, formNames] at hn
      obtain ⟨f', hf', hn'⟩ := mem_fNamesL.1 hn
      exact .inr ⟨fs, hfs, f', hf', hn'⟩
    · exact .inl h

/-- **The body's part of a let clause's trigger names no obligation.** -/
theorem let_body_reserved {tnf : Enf.TNFormula} (h : EF.letTriggersReservedOk tnf = true)
    {cl : Enf.Clause} (hcl : cl ∈ tnf.clauses.drop tnf.mainCount) {g : Enf.TF} {t0 : Enf.Trigger}
    (ht : cl.trigger = addG g t0) :
    ∀ n ∈ fNames (EF.triggerFormula t0), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true := by
  intro n hn
  simp only [EF.letTriggersReservedOk, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨hg, hf⟩ := h cl hcl
  rw [ht] at hg hf
  have key : EF.reservedName n = false := by
    rcases trigger_names hn with hn | ⟨fs, hfs, f, hf', hn⟩
    · simpa using hf n (by simpa [addG] using hn)
    · have hne : t0.guards.isEmpty = false := by
        cases hgs : t0.guards with
        | nil => rw [hgs] at hfs; cases hfs
        | cons _ _ => rfl
      have := hg (g :: fs) (by simp only [addG, hne]; exact List.mem_map_of_mem hfs)
      simp only [List.tail_cons, List.all_eq_true] at this
      simpa using this n (mem_fNamesL.2 ⟨f, hf', hn⟩)
  simpa [EF.reservedName] using key

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- **A request asked is its predicate.** -/
theorem asked_pred {σ : Draft.Str S.voc} {e : S.voc.ℰ} {xs : List S.voc.𝕍} {i : ℕ} {w : (S.voc.𝕍 → S.voc.𝔻)}
    (h : Asked σ e xs i w) : (Draft.Formula.pred e (xs.map Term.var)).sat σ w i := by
  simpa [Asked, Draft.Formula.sat, List.map_map, Function.comp_def, Term.eval] using h

/-- The request of a let, as `typeLetAuxSols` writes it, stands for its predicate on the
    parameters. -/
theorem request_formula (n : String) (args : List (Efc.TVar × Option Efc.Ty)) :
    formula (S := S) N (Enf.mkF (.pred n (args.map fun a => Enf.dummyVar a.1))) =
      some (.pred (N.ev n) ((args.map fun a => N.var a.1).map Term.var)) := by
  simp only [Enf.mkF, formula, form, Option.some.injEq, Draft.Formula.pred.injEq, true_and]
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [Enf.dummyVar] at ih
    simp only [List.map_cons, terms, term, Enf.dummyVar, ih]

end EnfflashVerified
