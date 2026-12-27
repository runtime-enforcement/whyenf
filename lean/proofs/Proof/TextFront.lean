/-
  **What `verifiedBuild` has checked** (`verifiedBuild_parts`): the formula given and its typed
  copy pass the front end's check, the formula given is closed with intervals in seconds, there is
  room for the numbers of its variables, the typed copy is in the verified fragment and compiles
  to the program, which passes the engine's checks.
-/
import Efc.Export

namespace EnfflashVerified
open Efc

theorem inFragment_of_why {fs : Bool} {sg : Sig} {f0 : TyFormula} {py : Option String} {t : Enf.TNFormula}
    (h : Fragment.why fs sg f0 py t = none) : Fragment.inFragment fs sg f0 py t = true := by
  unfold Fragment.why at h
  unfold Fragment.inFragment
  split at h
  · rename_i o ho
    simp only [Option.map_eq_none_iff, List.find?_eq_none] at h
    simp only [List.all_eq_true]
    intro x hx
    simpa using h x hx
  · cases h

/-- **What `verifiedBuild` has checked.** -/
theorem verifiedBuild_parts {fs : Bool} {sg : Sig} {f : Efc.Formula} {f0 : TyFormula} {py : Option String}
    {t : Enf.TNFormula} {o : Fragment.Out} (h : verifiedBuild fs sg f f0 py t = .ok o) :
    (∃ merge, frontOk (firstPass merge f) f0 = true) ∧ (fv f).isEmpty = true ∧ F.secsOk f = true ∧
    (F.allVars f).length + (F.allVars f0).length < 4294967296 ∧
    Fragment.inFragment fs sg f0 py t = true ∧ Fragment.build fs sg f0 py t = .ok o ∧
    Check.run o.l (Check.stableOf sg o.l) = .ok () ∧
    (∀ e, e ∈ fNames f ↔ e ∈ fNames f0) := by
  unfold verifiedBuild at h
  by_cases h1 : (frontOk (firstPass false f) f0 || frontOk (firstPass true f) f0) = true
  rotate_left
  · simp [h1, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  by_cases h2 : ((fv f).isEmpty && F.secsOk f) = true
  rotate_left
  · simp only [h1, h2, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure] at h
    cases h
  by_cases h3 : (F.allVars f).length + (F.allVars f0).length < 4294967296
  rotate_left
  · simp only [h1, h2, h3, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure] at h
    cases h
  by_cases h3' : ((fNames f).all (· ∈ fNames f0) && (fNames f0).all (· ∈ fNames f)) = true
  rotate_left
  · simp only [h1, h2, h3, h3', Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure] at h
    cases h
  cases h4 : Fragment.why fs sg f0 py t with
  | some e =>
    simp only [h1, h2, h3, h3', h4, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure] at h
    cases h
  | none =>
  cases h5 : Fragment.build fs sg f0 py t with
  | error e =>
    simp only [h1, h2, h3, h3', h4, h5, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases h
  | ok o' =>
  cases h6 : Check.run o'.l (Check.stableOf sg o'.l) with
  | error e =>
    simp only [h1, h2, h3, h3', h4, h5, h6, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases h
  | ok u =>
  simp only [h1, h2, h3, h3', h4, h5, h6, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases h
  rw [Bool.and_eq_true] at h2
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h3'
  have h1 : ∃ merge, frontOk (firstPass merge f) f0 = true := by
    rcases Bool.or_eq_true_iff.1 h1 with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  exact ⟨h1, h2.1, h2.2, h3, inFragment_of_why h4, rfl, h6, fun e =>
    ⟨fun he => by simpa using h3'.1 e he, fun he => by simpa using h3'.2 e he⟩⟩

end EnfflashVerified
