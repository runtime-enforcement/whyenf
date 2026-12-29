/-
  **The unverified search makes no difference** (`search_irrelevant`): if it returns only solutions of the constraints that it gets, the compiler accepts the same
  policies as with a search that finds nothing (`Plain`). `accepted_solution`: what is accepted has a solution that passes all stages (first step from "accepted" to a type).
-/
import Proof.New.Typing.Candidates
import Proof.Front.Chain
open Efc
open EnfflashVerified (MFOTL)
namespace Accepted

/-- The search returns only solutions of the constraints that it gets. -/
def Honest (sg : Pol.PSig) (ex : Nat → Enf.NFormula → Except String Enf.TNFormula) : Prop :=
  ∀ s, parseSig sg.text = .ok s → ∀ k nf t, ex k nf = .ok t →
    ∃ sols cs c d q, nf.sols = .possible sols ∧ (cs, c, d) ∈ sols ∧ Enf.solution (Pol.readable s) nf cs c d = .ok (some (t, q))

/-- The compiler accepts `φ` with a search that finds nothing. -/
def Plain (py : Option String) (fs : Bool) (sg : Pol.PSig) (φ : MFOTL) : Prop :=
  ∃ r, Pol.compileFullWith (m := Id) (fun _ _ => .error "") py fs sg φ = .ok r

/-- The compiler accepts the version `ψ` without the search. -/
def Good (py : Option String) (fs : Bool) (sg : Pol.PSig) (ψ : MFOTL) : Prop :=
  ∃ s f f0 nf, Pol.front sg ψ = .ok (s, f) ∧ verifiedFront fs s f = .ok (f0, nf) ∧ firstStage py fs s f f0 nf ≠ none

theorem front_sig {sg : Pol.PSig} {ψ s f} (h : Pol.front sg ψ = .ok (s, f)) : ∃ s0, parseSig sg.text = .ok s0 ∧ s = Pol.readable s0 := by
  unfold Pol.front at h
  dsimp only at h
  obtain ⟨s0, h0, h⟩ := Enf.except_bind_ok h
  refine ⟨s0, h0, ?_⟩
  generalize Pol.readable s0 = s1 at h ⊢
  split at h
  · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  swap
  · cases h
  split at h
  · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  obtain ⟨g, -, h⟩ := Enf.except_bind_ok h
  cases h
  rfl

theorem compileAny_iff {ex : Enf.NFormula → Except String Enf.TNFormula} {py fs s f} :
    (∃ r, compileAny (m := Id) ex py fs s f = .ok r) ↔ ∃ f0 nf, verifiedFront fs s f = .ok (f0, nf) ∧
      ((∃ t r, ex nf = .ok t ∧ stages py fs s f f0 t = .ok r) ∨ firstStage py fs s f f0 nf ≠ none) := by
  unfold compileAny
  cases hv : verifiedFront fs s f with
  | error e => simp [pure]
  | ok p =>
    obtain ⟨f0, nf⟩ := p
    dsimp only [bind, pure]
    constructor
    · rintro ⟨r, h⟩
      refine ⟨f0, nf, rfl, ?_⟩
      split at h
      · rename_i r' hr
        cases he : ex nf with
        | error e => rw [he] at hr; cases hr
        | ok t => rw [he] at hr; exact .inl ⟨t, r', rfl, hr⟩
      · split at h
        · rename_i hs; exact .inr (by rw [hs]; exact Option.some_ne_none _)
        · cases h
    · rintro ⟨f0', nf', e, h⟩
      cases e
      split
      · exact ⟨_, rfl⟩
      · rename_i e he
        rcases h with ⟨t, r, ht, hr⟩ | h
        · rw [ht] at he; exact absurd (hr.symm.trans he) (by intro h; cases h)
        · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h
          rw [hr]; exact ⟨_, rfl⟩

theorem once_iff {ex : Enf.NFormula → Except String Enf.TNFormula} {py fs sg ψ} :
    (∃ r, Pol.compileOnceWith (m := Id) ex py fs sg ψ = .ok r) ↔
      ∃ s f, Pol.front sg ψ = .ok (s, f) ∧ ∃ r, compileAny (m := Id) ex py fs s f = .ok r := by
  unfold Pol.compileOnceWith Pol.compileOnceBy
  cases hf : Pol.front sg ψ with
  | error e => simp [pure]
  | ok p =>
    obtain ⟨s, f⟩ := p
    dsimp only [bind, pure]
    constructor
    · rintro ⟨r, h⟩
      refine ⟨s, f, rfl, ?_⟩
      split at h
      · cases h
      · rename_i o c hc; exact ⟨_, hc⟩
    · rintro ⟨s', f', e, r, hc⟩
      cases e
      rw [hc]
      obtain ⟨o, c⟩ := r
      dsimp only
      rw [if_neg (by rw [compileAny_names hc]; exact Bool.false_ne_true)]
      exact ⟨_, rfl⟩

/-- One version of the policy, with an honest search. -/
theorem once_good {ex : Nat → Enf.NFormula → Except String Enf.TNFormula} {py fs sg ψ} (h : Honest sg ex) (k : Nat) :
    (∃ r, Pol.compileOnceWith (m := Id) (ex k) py fs sg ψ = .ok r) ↔ Good py fs sg ψ := by
  rw [once_iff]
  constructor
  · rintro ⟨s, f, hf, hc⟩
    obtain ⟨f0, nf, hv, hc⟩ := compileAny_iff.1 hc
    refine ⟨s, f, f0, nf, hf, hv, ?_⟩
    rcases hc with ⟨t, r, ht, hr⟩ | hc
    · obtain ⟨s0, hp, rfl⟩ := front_sig hf
      obtain ⟨sols, cs, c, d, q, hs, hm, hq⟩ := h _ hp k nf t ht
      intro hn
      exact firstGood_some hs hm hq hr (Option.or_eq_none_iff.1 hn).1
    · exact hc
  · rintro ⟨s, f, f0, nf, hf, hv, hg⟩
    exact ⟨s, f, hf, compileAny_iff.2 ⟨f0, nf, hv, .inr hg⟩⟩

theorem tryAll_good {py fs sg} : ∀ {φs : List MFOTL} {ex : Nat → Enf.NFormula → Except String Enf.TNFormula}, Honest sg ex →
    ((∃ r, Pol.tryAll (m := Id) ex py fs sg φs = some r) ↔ ∃ ψ ∈ φs, Good py fs sg ψ)
  | [], ex, _ => by simp [Pol.tryAll, pure]
  | ψ :: φs, ex, h => by
    have ih := tryAll_good (py := py) (fs := fs) (φs := φs) (ex := fun k => ex (k + 1)) fun s hs k => h s hs (k + 1)
    have h1 := once_good (py := py) (fs := fs) (ψ := ψ) h 0
    unfold Pol.tryAll
    dsimp only [bind, pure]
    rw [List.exists_mem_cons_iff, ← h1, ← ih]
    split
    · rename_i r hr; exact ⟨fun _ => .inl ⟨r, hr⟩, fun _ => ⟨r, rfl⟩⟩
    · rename_i e he
      exact ⟨.inr, fun h => h.elim (fun ⟨r, hr⟩ => absurd (hr.symm.trans he) (by intro h; cases h)) id⟩

/-- **The compiler accepts `φ`**, with an honest search, if and only if it accepts one of its versions without the search. -/
theorem full_iff {ex : Nat → Enf.NFormula → Except String Enf.TNFormula} {py fs sg φ} (h : Honest sg ex) :
    (∃ r, Pol.compileFullWith (m := Id) ex py fs sg φ = .ok r) ↔ ∃ ψ ∈ tries sg φ, Good py fs sg ψ := by
  have h0 := once_good (py := py) (fs := fs) (ψ := φ) h 0
  have h1 := tryAll_good (py := py) (fs := fs) (sg := sg) (φs := if Pol.fits sg φ then Pol.candidates (sg.events.map fun d => (d.event, d.causable, d.suppressable)) (Pol.types sg.text)
    (EF.startAt (sg.events.map (·.event) ++ Pol.names φ)) φ else []) (ex := fun k => ex (k + 1)) fun s hs k => h s hs (k + 1)
  unfold tries Pol.compileFullWith
  dsimp only [bind, pure]
  rw [List.exists_mem_cons_iff, ← h0, ← h1]
  split
  · rename_i r hr; exact ⟨fun _ => .inl ⟨r, hr⟩, fun _ => ⟨r, rfl⟩⟩
  · rename_i e he
    split
    · rename_i r hr; exact ⟨fun _ => .inr ⟨r, hr⟩, fun _ => ⟨r, rfl⟩⟩
    · rename_i hn
      refine ⟨fun ⟨r, hr⟩ => (by cases hr), fun h => ?_⟩
      rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact absurd (hr.symm.trans he) (by intro h; cases h)
      · exact absurd (hr.symm.trans hn) (by intro h; cases h)

theorem honest_none (sg : Pol.PSig) : Honest sg fun _ _ => .error "" := fun _ _ _ _ _ h => by cases h

/-- **The search makes no difference.** -/
theorem search_irrelevant {ex : Nat → Enf.NFormula → Except String Enf.TNFormula} {py fs sg φ} (h : Honest sg ex) :
    (∃ r, Pol.compileFullWith (m := Id) ex py fs sg φ = .ok r) ↔ Plain py fs sg φ :=
  (full_iff h).trans (full_iff (honest_none sg)).symm

/-- `firstGood` gives the result of a solution. -/
theorem firstGood_solution {α : Type} {build : Enf.TNFormula → Except String α} {sg nf} (h : Enf.firstGood build sg nf ≠ none) :
    ∃ sols cs c d t q r, nf.sols = .possible sols ∧ (cs, c, d) ∈ sols ∧ Enf.solution sg nf cs c d = .ok (some (t, q)) ∧ build t = .ok r := by
  obtain ⟨r, h⟩ := Option.ne_none_iff_exists'.1 h
  unfold Enf.firstGood at h
  split at h
  · cases h
  · rename_i sols hs
    obtain ⟨⟨cs, c, d⟩, hm, h⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at h
    split at h
    · rename_i t q ht
      cases hb : build t with
      | error e => rw [hb] at h; cases h
      | ok r' => exact ⟨sols, cs, c, d, t, q, r', hs, hm, ht, hb⟩
    · cases h

/-- **What is accepted has a solution that passes all stages.** -/
theorem accepted_solution {py fs sg φ} (h : Plain py fs sg φ) :
    ∃ ψ ∈ tries sg φ, ∃ s f f0 nf nf' sols cs c d t q r, Pol.front sg ψ = .ok (s, f) ∧ verifiedFront fs s f = .ok (f0, nf) ∧
      (nf' = nf ∨ secondRun fs s f0 nf = some nf') ∧ nf'.sols = .possible sols ∧ (cs, c, d) ∈ sols ∧
      Enf.solution s nf' cs c d = .ok (some (t, q)) ∧ stages py fs s f f0 t = .ok r := by
  obtain ⟨ψ, hψ, s, f, f0, nf, h1, h2, h3⟩ := (full_iff (honest_none sg)).1 h
  refine ⟨ψ, hψ, s, f, f0, nf, ?_⟩
  unfold firstStage at h3
  by_cases h4 : Enf.firstGood (stages py fs s f f0) s nf = none
  · rw [h4, Option.none_or] at h3
    obtain ⟨r, h3⟩ := Option.ne_none_iff_exists'.1 h3
    obtain ⟨nf', h5, h6⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨sols, cs, c, d, t, q, r', a, b, e, g⟩ := firstGood_solution (h6 ▸ Option.some_ne_none r)
    exact ⟨nf', sols, cs, c, d, t, q, r', h1, h2, .inr h5, a, b, e, g⟩
  · obtain ⟨sols, cs, c, d, t, q, r', a, b, e, g⟩ := firstGood_solution h4
    exact ⟨nf, sols, cs, c, d, t, q, r', h1, h2, .inl rfl, a, b, e, g⟩

end Accepted
