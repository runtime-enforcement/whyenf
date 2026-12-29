/-
  **The tool accepts as soon as one of its candidates has one solution that passes all checks**, whatever the extraction
  (and z3) says. About `Pol.compileFullWith`, what the binary runs.
-/
import Efc.Pol
open Efc
open EnfflashVerified (MFOTL)
namespace Accepted

/-- The policies that the binary tries, in order: `φ`, and if `φ` fits the signature, its rewritten forms. -/
def tries (sg : Pol.PSig) (φ : MFOTL) : List MFOTL :=
  φ :: if Pol.fits sg φ then Pol.candidates (sg.events.map fun d => (d.event, d.causable, d.suppressable)) (Pol.types sg.text)
    (EF.startAt (sg.events.map (·.event) ++ Pol.names φ)) φ else []

/-- All stages work for the policy `ψ`, with one of the solutions of its normal form, or of that of the second run (with tables as guards). -/
structure Stages (py : Option String) (fs : Bool) (sg : Pol.PSig) (ψ : MFOTL) (s : Efc.Sig) (f : Efc.Formula)
    (f0 : TyFormula) (nf : Enf.NFormula) (t : Enf.TNFormula) (o : Fragment.Out) (c : Core.Compiled) : Prop where
  front : Pol.front sg ψ = .ok (s, f)
  typed : verifiedFront fs s f = .ok (f0, nf)
  solution : ∃ nf', (nf' = nf ∨ secondRun fs s f0 nf = some nf') ∧ ∃ sols cs k d q, nf'.sols = .possible sols ∧ (cs, k, d) ∈ sols ∧
    Enf.solution s nf' cs k d = .ok (some (t, q))
  build : verifiedBuild fs s f f0 py t = .ok o
  bytes : Encode.checked s o.l = .ok c
  names : c.names.contains "~tp" = false

theorem stages_names {py fs s f f0 t} {r : Fragment.Out × Core.Compiled} (h : stages py fs s f f0 t = .ok r) :
    r.2.names.contains "~tp" = false := by
  unfold stages at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hn
    cases h
    simpa using hn

theorem compileAny_names {ex : Enf.NFormula → Except String Enf.TNFormula} {py fs s f} {r : Fragment.Out × Core.Compiled}
    (h : compileAny (m := Id) ex py fs s f = .ok r) : r.2.names.contains "~tp" = false := by
  unfold compileAny at h
  split at h
  · cases h
  rename_i f0 nf hv
  dsimp only [bind, pure] at h
  split at h
  · rename_i r' hr
    cases h
    cases he : ex nf with
    | error e => rw [he] at hr; cases hr
    | ok t => rw [he] at hr; exact stages_names hr
  · split at h
    · rename_i r' hg
      cases h
      rcases Option.or_eq_some_iff.1 hg with hg | ⟨-, hg⟩
      · obtain ⟨t, ht⟩ := firstGood_ok hg; exact stages_names ht
      · obtain ⟨nf', -, hg⟩ := Option.bind_eq_some_iff.1 hg
        obtain ⟨t, ht⟩ := firstGood_ok hg; exact stages_names ht
    · cases h

/-- A solution that passes `stages` is found by `firstGood`. -/
theorem firstGood_some {α : Type} {build : Enf.TNFormula → Except String α} {sg nf sols cs c d t q r} (hs : nf.sols = .possible sols) (hm : (cs, c, d) ∈ sols)
    (ht : Enf.solution sg nf cs c d = .ok (some (t, q))) (hr : build t = .ok r) : Enf.firstGood build sg nf ≠ none := fun hn => by
  unfold Enf.firstGood at hn
  rw [hs] at hn
  have := List.findSome?_eq_none_iff.1 hn _ hm
  dsimp only at this
  rw [ht] at this
  dsimp only at this
  rw [hr] at this
  cases this

/-- `compileAny_of` for the second run. -/
theorem compileAny_second {ex : Enf.NFormula → Except String Enf.TNFormula} {py fs sg f f0 nf nf' sols cs c d t q r}
    (hv : verifiedFront fs sg f = .ok (f0, nf)) (h2 : secondRun fs sg f0 nf = some nf') (hs : nf'.sols = .possible sols) (hm : (cs, c, d) ∈ sols)
    (ht : Enf.solution sg nf' cs c d = .ok (some (t, q))) (hr : stages py fs sg f f0 t = .ok r) : ∃ r', compileAny (m := Id) ex py fs sg f = .ok r' := by
  unfold compileAny
  rw [hv]
  dsimp only [bind, pure]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · rename_i hn
      have hn := (Option.or_eq_none_iff.1 hn).2
      rw [h2] at hn
      exact (firstGood_some hs hm ht hr hn).elim

theorem Stages.once {py fs sg ψ s f f0 nf t o c} (h : Stages py fs sg ψ s f f0 nf t o c) (ex : Enf.NFormula → Except String Enf.TNFormula) :
    ∃ r, Pol.compileOnceWith (m := Id) ex py fs sg ψ = .ok r := by
  obtain ⟨h1, h2, ⟨nf', hw, sols, cs, k, d, q, hs, hm, ht⟩, h4, h5, h6⟩ := h
  have hr : stages py fs s f f0 t = .ok (o, c) := by unfold stages; rw [h4]; dsimp only; rw [h5]; dsimp only; rw [h6]; rfl
  obtain ⟨r, hc⟩ : ∃ r, compileAny (m := Id) ex py fs s f = .ok r := by
    rcases hw with rfl | hw
    · exact compileAny_of (ex := ex) h2 hs hm ht hr
    · exact compileAny_second (ex := ex) h2 hw hs hm ht hr
  refine ⟨r, ?_⟩
  unfold Pol.compileOnceWith Pol.compileOnceBy
  rw [h1]
  dsimp only [bind, pure]
  rw [hc]
  obtain ⟨o', c'⟩ := r
  dsimp only
  rw [if_neg (by rw [compileAny_names hc]; exact Bool.false_ne_true)]

theorem tryAll_of {py fs sg} : ∀ {φs : List MFOTL} {ex : Nat → Enf.NFormula → Except String Enf.TNFormula} {ψ}, ψ ∈ φs →
    (∀ ex : Enf.NFormula → Except String Enf.TNFormula, ∃ r, Pol.compileOnceWith (m := Id) ex py fs sg ψ = .ok r) →
    ∃ r, Pol.tryAll (m := Id) ex py fs sg φs = some r
  | φ :: φs, ex, ψ, hm, h => by
    unfold Pol.tryAll
    dsimp only [bind, pure]
    split
    · exact ⟨_, rfl⟩
    · rename_i e he
      rcases List.mem_cons.1 hm with rfl | hm
      · obtain ⟨r, hr⟩ := h (ex 0)
        exact absurd (hr.symm.trans he) (by intro h; cases h)
      · exact tryAll_of hm h

/-- **Accepted**, for every answer `ex` of the extraction in each attempt. -/
theorem accepted {py fs sg φ ψ s f f0 nf t o c} (hψ : ψ ∈ tries sg φ) (h : Stages py fs sg ψ s f f0 nf t o c)
    (ex : Nat → Enf.NFormula → Except String Enf.TNFormula) : ∃ r, Pol.compileFullWith (m := Id) ex py fs sg φ = .ok r := by
  unfold Pol.compileFullWith
  dsimp only [bind, pure]
  split
  · exact ⟨_, rfl⟩
  · rename_i e he
    rcases List.mem_cons.1 hψ with rfl | hψ
    · obtain ⟨r, hr⟩ := h.once (ex 0)
      exact absurd (hr.symm.trans he) (by intro h; cases h)
    · obtain ⟨r, hr⟩ := tryAll_of (ex := fun k => ex (k + 1)) hψ fun ex => h.once ex
      rw [hr]
      exact ⟨_, rfl⟩


end Accepted
