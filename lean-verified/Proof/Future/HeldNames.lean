/-
  **The names of a held excuse are those of its held let** (`heldOk_names`): the formula `g`
  whose held let `heldOk` checked names only what the body of that let names, since
  `heldSpec` makes the body `once g` (or `once` of a predicate of `g`'s name), and `==` keeps
  the names of formulas (`fNames_beq`).
-/
import Proof.Compiler.HeldSem

namespace EnfflashVerified
open Efc

mutual
theorem fNames_beq : ∀ (f g : Enf.TF), Efc.F.beq f g = true → fNames f = fNames g
  | .mk f _, .mk g _, h => by
    simp only [Efc.F.beq, Bool.and_eq_true] at h
    simp only [fNames]; exact formNames_beq f g h.1

theorem formNames_beq : ∀ (f g : Efc.Form Efc.TVar Unit), Efc.Form.beq f g = true → formNames f = formNames g
  | .TT, g, h => by cases g <;> simp_all [Efc.Form.beq, formNames]
  | .FF, g, h => by cases g <;> simp_all [Efc.Form.beq, formNames]
  | .eqConst .., g, h => by cases g <;> simp_all [Efc.Form.beq, formNames]
  | .pred e ts, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, -⟩ := h; rfl
  | .pred' e ts f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, -⟩, h⟩ := h
    simp only [formNames, fNames_beq f _ h]
  | .flet e ty vs f1 f2, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, -⟩, -⟩, h1⟩, h2⟩ := h
    simp only [formNames, fNames_beq f1 _ h1, fNames_beq f2 _ h2]
  | .flet' e ty vs f1 f2, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, -⟩, -⟩, h1⟩, h2⟩ := h
    simp only [formNames, fNames_beq f1 _ h1, fNames_beq f2 _ h2]
  | .agg s op x y f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]
  | .top s op x y f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]
  | .neg f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true] at h
    simp only [formNames, fNames_beq f _ h]
  | .and s fs, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNamesL_beq fs _ h.2]
  | .or s fs, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNamesL_beq fs _ h.2]
  | .imp s f1 f2, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f1 _ h.1.2, fNames_beq f2 _ h.2]
  | .exists x f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]
  | .forall x f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]
  | .prev i f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]
  | .next i f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]
  | .once i f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]
  | .eventually i f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]
  | .historically i f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]
  | .always i f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]
  | .since s i f1 f2, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f1 _ h.1.2, fNames_beq f2 _ h.2]
  | .until s i f1 f2, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f1 _ h.1.2, fNames_beq f2 _ h.2]
  | .type f _, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.1]
  | .label _ f, g, h => by
    cases g <;> simp only [Efc.Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [formNames, fNames_beq f _ h.2]

theorem fNamesL_beq : ∀ (fs gs : List Enf.TF), Efc.listBeq fs gs = true → fNamesL fs = fNamesL gs
  | [], [], _ => rfl
  | f :: fs, g :: gs, h => by
    simp only [Efc.listBeq, Bool.and_eq_true] at h
    simp only [fNamesL, fNames_beq f g h.1, fNamesL_beq fs gs h.2]
  | [], _ :: _, h => by simp [Efc.listBeq] at h
  | _ :: _, [], h => by simp [Efc.listBeq] at h
end

theorem heldSpecMake_body {ctx : Enf.Ctx} {m : Enf.LetMap} {window : Efc.Interval} {a : Int}
    {params : List Efc.TVar} {f : Enf.TF} {args : List Enf.TT} {hs : Enf.HeldSpec}
    (h : Enf.heldSpecMake ctx m window a params f args = .ok (some hs)) :
    hs.body = Enf.mkF (.once window f) := by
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
      subst h; rfl

/-- The names of the formula of a held spec are names of its body. -/
theorem heldSpec_names {ctx : Enf.Ctx} {m : Enf.LetMap} {i : Efc.Interval} {f : Enf.TF}
    {hs : Enf.HeldSpec} (h : Enf.heldSpec ctx m i f = .ok (some hs)) :
    ∀ n ∈ fNames f, n ∈ fNames hs.body := by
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
        rw [heldSpecMake_body hmk]
        intro n hn; simpa [Enf.mkF, fNames, formNames] using hn
      | none =>
        simp only [bind, Except.bind] at h
        split at h
        · rename_i r trms hform
          split at h
          · rename_i pd hpd
            split at h
            · rename_i params hparams
              split at h
              · rw [heldSpecMake_body h]
                intro n hn
                cases f with
                | mk fm _ =>
                  change fm = _ at hform
                  subst hform
                  simpa [Enf.mkF, fNames, formNames] using hn
              · cases h
            · cases h
          · cases h
        · cases h

/-- **The names of a held excuse's formula are names of its held let's body.** -/
theorem heldOk_names {ctx : Enf.Ctx} {m : Enf.LetMap} {hl : List Enf.LetD} {i : Efc.Interval} {g : Enf.TF}
    {h : Enf.Held} (hok : Enf.heldOk ctx m hl i g (some h) = true) :
    ∃ ld ∈ hl, ∀ n ∈ fNames g, n ∈ fNames ld.body := by
  obtain ⟨hs, hspec, -, -, -, ld, hld, -, hb, -⟩ := heldOk_spec hok
  refine ⟨ld, hld, fun n hn => ?_⟩
  rw [← fNames_beq _ _ hb]
  exact heldSpec_names hspec n hn

end EnfflashVerified
