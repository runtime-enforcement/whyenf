/-
  The trigger of the held let that `heldOk` accepts has a translatable filter
  (`heldOk_filter`): the filter `heldSpecMake` makes is the past-only version of a
  translatable one (`pastUnder_some`), and the held let's trigger is equal to it for `==`.
-/
import Proof.Compiler.HeldSem
import Proof.Compiler.PastSome

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

theorem heldSpecMake_filter {ctx : Enf.Ctx} {m : Enf.LetMap} {window : Efc.Interval} {a : Int}
    {params : List Efc.TVar} {f : Enf.TF} {args : List Enf.TT} {hs : Enf.HeldSpec}
    (hN : DomOk N) (h : Enf.heldSpecMake ctx m window a params f args = .ok (some hs))
    (hok : Ok (S := S) N f) : (formula (S := S) N hs.trigger.filter).isSome := by
  unfold Enf.heldSpecMake at h
  cases hqf : Enf.hasQuant f
  case true => simp [hqf] at h; cases h
  simp only [hqf, Bool.false_eq_true, ↓reduceIte] at h
  generalize hfold : List.foldr (Enf.quantStep ctx m true) (some (Enf.Trigger.make f)) params = r at h
  cases r with
  | none => cases h
  | some t =>
    simp only at h
    generalize hpu : Enf.pastUnder true t.filter = pu at h
    cases pu with
    | error e => cases h
    | ok f' =>
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      have hm : TOk (S := S) N (Enf.Trigger.make f) := ⟨by simp [Enf.Trigger.make, GOk], hok⟩
      obtain ⟨⟨_, hokf⟩, -, -⟩ := quantFold_ok hN params hm hfold
      obtain ⟨φ, hφ⟩ := hokf.2
      exact pastUnder_some N true t.filter f' hpu (by rw [hφ]; rfl)

theorem heldSpec_filter (hN : DomOk N) {ctx : Enf.Ctx} {m : Enf.LetMap} {i : Efc.Interval} {f : Enf.TF}
    {hs : Enf.HeldSpec} (h : Enf.heldSpec ctx m i f = .ok (some hs)) (hok : Ok (S := S) N f) :
    (formula (S := S) N hs.trigger.filter).isSome := by
  unfold Enf.heldSpec at h
  cases i with
  | U a0 => cases h
  | B a0 bnd =>
    simp only [Enf.Interval.left] at h
    by_cases hge : bnd.minSeconds ≥ a0.minSeconds
    swap
    · rw [if_neg hge] at h; cases h
    rw [if_pos hge] at h
    generalize hmk : Enf.heldSpecMake ctx m _ _ (Efc.fv f) f _ = r at h
    cases r with
    | error e => cases h
    | ok o =>
      cases o with
      | some hs1 =>
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        exact heldSpecMake_filter hN hmk hok
      | none =>
        simp only [bind, Except.bind] at h
        split at h
        · rename_i r trms hform
          split at h
          · rename_i pd hpd
            split at h
            · rename_i params hparams
              split at h
              · have hokI : Ok (S := S) N (Enf.mkF (.pred r (params.map Enf.dummyVar))) := ⟨rfl, _, rfl⟩
                exact heldSpecMake_filter hN h hokI
              · cases h
            · cases h
          · cases h
        · cases h

/-- **The held let that `heldOk` accepts has a translatable filter.** -/
theorem heldOk_filter (hN : DomOk N) (hid : IdentVar N) {ctx : Enf.Ctx} {m : Enf.LetMap} {hl : List Enf.LetD}
    {i : Efc.Interval} {g : Enf.TF} {h : Enf.Held} (hok : Enf.heldOk ctx m hl i g (some h) = true)
    (hg : Ok (S := S) N g) :
    ∃ ld ∈ hl, ld.name = h.name ∧ ∃ w t, ld.switchPos = some (.once w t) ∧
      (formula (S := S) N t.filter).isSome := by
  obtain ⟨hs, hspec, -, -, -, ld, hld, hn, -, -, t, hsw, ht⟩ := heldOk_spec hok
  obtain ⟨-, hpl, -⟩ := heldSpec_sound hN hid hspec hg
  refine ⟨ld, hld, hn, _, t, hsw, ?_⟩
  change (Enf.listBeq hs.trigger.guards t.guards && hs.trigger.filter == t.filter) = true at ht
  simp only [Bool.and_eq_true] at ht
  rw [← formula_beq (S := S) hN hs.trigger.filter t.filter ht.2 hpl.2]
  exact heldSpec_filter hN hspec hg

end EnfflashVerified
