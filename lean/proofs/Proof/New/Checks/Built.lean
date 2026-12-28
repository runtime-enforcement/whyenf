import Proof.New.Checks.Easy
import Proof.New.Checks.ProgramNames
import Proof.New.Checks.Effects
import Proof.New.Checks.Names
import Proof.Compiler.Checked
import Efc.Export

/-! **Checks 2, 3, 4, 8, 9, 10, 11, 16, 17 and 20 of `Fragment.checks` are true of every program the compiler builds**, and the bytes
(`stages_ok`): after `verifiedBuild`, only the size messages of `Encode.checked` are left. -/

namespace EnfflashVerified.Checks
open Efc EnfflashVerified.NoCircle
open Efc.EF (reservedName)

/-- What `Fragment.build` runs. -/
theorem build_parts {fs : Bool} {sg : Efc.Sig} {f0 : TyFormula} {py : Option String} {t : Enf.TNFormula} {o : Fragment.Out}
    (h : Fragment.build fs sg f0 py t = .ok o) :
    lformulaChecked fs false f0 (sg.usedNames f0) = .ok o.lf ∧ EF.compileFront sg py o.lf t = .ok o.pg ∧
      EF.revalidate sg t true = .ok o.tnf' ∧ (Load.loadGo o.pg).run {} = .ok (o.l, o.sf) ∧ Load.load o.pg = .ok o.l := by
  unfold Fragment.build at h
  obtain ⟨lf, h1, h⟩ := Enf.except_bind_ok h
  obtain ⟨pg, h2, h⟩ := Enf.except_bind_ok h
  obtain ⟨t', h3, h⟩ := Enf.except_bind_ok h
  obtain ⟨⟨l, sf⟩, h4, h⟩ := Enf.except_bind_ok h
  obtain ⟨l', h5, h⟩ := Enf.except_bind_ok h
  cases h
  obtain ⟨-, sf', -, -, -, -, -, -, -, -, -, -, -, -, -, h6⟩ := LoadProof.load_full h5
  rw [h4] at h6; cases h6
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The program is `compile`'s, of the revalidated result. -/
theorem compile_of {sg : Efc.Sig} {py : Option String} {lf : LFormula TVar} {t t' : Enf.TNFormula} {pg : EF.Program}
    (h : EF.compileFront sg py lf t = .ok pg) (hv : EF.revalidate sg t true = .ok t') : EF.compile sg py t' = .ok pg := by
  have h := (Front.compileFront_all h).2.2.2.2.2.2.1
  obtain ⟨t1, h1, h2, -⟩ := checked_main h
  rw [hv] at h1; cases h1; exact h2

variable {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs : Bool}
  {t : Enf.TNFormula} {py : Option String} {o : Fragment.Out}

/-- The checks that need nothing about the policy. -/
theorem checks_any (h : Fragment.build fs sg f0 py t = .ok o) :
    t.mainReplay.isSome = true ∧ EF.extraOk o.lf o.tnf' = true ∧ RunCheck.namesOk o.l = true ∧ RunCheck.checksOk o.l = true ∧
      RunCheck.cmpsOk o.sf o.l = true ∧ Arity.namesApart o.sf = true ∧ Arity.namesKept sg f0 = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := build_parts h
  exact ⟨mainReplay_true h2, extraOk_true h1 _, namesOk_load h5, checksOk_load h5, cmpsOk_load h5 h4, namesApart_load h4, namesKept_true sg f0⟩

/-- Those on the names of the policy: checks 2, 9 and 20, and no relation `~tp`. -/
theorem checks_names (hr : Efc.Pol.renameLets evs φ = some φ') (hs : Efc.Pol.resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hev : ∀ e ∈ sg.eventNames, reservedName e = false) (hev' : ∀ e ∈ sg.eventNames, e ≠ "~tp" → Efc.Pol.ownNames.contains e = false)
    (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) (hE : Enforceable sg) :
    (EF.evsApart f0 t && EF.posApart f0 o.tnf') = true ∧ Sizes.noOblNames f0 = true ∧ RunCheck.tpArOk o.l = true ∧ "~tp" ∉ o.l.names := by
  obtain ⟨-, h2, h3, -, h5⟩ := build_parts h
  obtain ⟨n1, n2⟩ := tp_names hr hs hf hev' ht h3 (effectsNamed hE h2 h3) (compile_of h2 h3) h5
  exact ⟨check2 hr hs hf hev ht h3, check20 hr hs hf hev, tpArOk_load h5 n2, n1⟩

/-- `verifiedBuild` ran `Fragment.build`. -/
theorem build_of (h : verifiedBuild fs sg f f0 py t = .ok o) : Fragment.build fs sg f0 py t = .ok o := by
  unfold verifiedBuild at h
  dsimp only at h
  iterate 5
    split at h
    · exact absurd h (Front.throw_bind_ne _ _ _)
    rw [pure_bind] at h
  obtain ⟨o', h1, h⟩ := Enf.except_bind_ok h
  obtain ⟨_, -, h⟩ := Enf.except_bind_ok h
  cases h; exact h1

/-- The messages of `Encode.checked`, all on sizes. -/
def SizeMsg (e : String) : Prop :=
  e = "an integer constant is too large (beyond 64 bits)" ∨ e = "a function, an aggregation or an event has too many arguments" ∨
    e = "the program is too large"

/-- **After `verifiedBuild`, the bytes are made or a size message is given.** -/
theorem stages_ok (hr : Efc.Pol.renameLets evs φ = some φ') (hs : Efc.Pol.resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hev : ∀ e ∈ sg.eventNames, reservedName e = false) (hev' : ∀ e ∈ sg.eventNames, e ≠ "~tp" → Efc.Pol.ownNames.contains e = false)
    (ht : Result nf t) (h : verifiedBuild fs sg f f0 py t = .ok o) (hE : Enforceable sg) :
    (∃ c, stages py fs sg f f0 t = .ok (o, c)) ∨ ∃ e, stages py fs sg f f0 t = .error e ∧ SizeMsg e := by
  have hb := build_of h
  have no := (checks_names hr hs hf hev hev' ht hb hE).2.2.2
  unfold stages
  rw [h]
  dsimp only
  have hc : ∀ c, Encode.checked sg o.l = .ok c → c.names = o.l.names := fun c hc => by
    unfold Encode.checked at hc
    dsimp only at hc
    split at hc; · cases hc
    split at hc; · cases hc
    split at hc; · cases hc
    cases hc; rfl
  cases he : Encode.checked sg o.l with
  | ok c =>
    refine .inl ⟨c, ?_⟩
    dsimp only
    rw [if_neg (by rw [hc c he]; simpa using no)]
  | error e =>
    refine .inr ⟨e, rfl, ?_⟩
    unfold Encode.checked at he
    dsimp only at he
    split at he; · cases he; exact .inl rfl
    split at he; · cases he; exact .inr (.inl rfl)
    split at he; · cases he; exact .inr (.inr rfl)
    cases he

/-- **Both, for what `front` gives**: no premise on the policy or the signature is left. -/
theorem front_checks {ps : Efc.Pol.PSig} {ψ : MFOTL} (h0 : Efc.Pol.front ps ψ = .ok (sg, f)) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (h : verifiedBuild fs sg f f0 py t = .ok o) :
    ((EF.evsApart f0 t && EF.posApart f0 o.tnf') = true ∧ Sizes.noOblNames f0 = true ∧ RunCheck.tpArOk o.l = true ∧ "~tp" ∉ o.l.names) ∧
      ((∃ c, stages py fs sg f f0 t = .ok (o, c)) ∨ ∃ e, stages py fs sg f f0 t = .error e ∧ SizeMsg e) := by
  obtain ⟨hev, hev', φ1, hr, hs⟩ := front_events h0
  have hE := enforceable_of (front_sigOk h0)
  exact ⟨checks_names hr hs hf hev hev' ht (build_of h) hE, stages_ok hr hs hf hev hev' ht h hE⟩

#print axioms front_checks
#print axioms checks_any
#print axioms checks_names
#print axioms stages_ok
end EnfflashVerified.Checks
