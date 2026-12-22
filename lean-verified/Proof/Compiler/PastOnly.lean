/-
  `makePastOnly` leaves a past-only formula (no `NEXT`, `UNTIL`, `EVENTUALLY` or `ALWAYS`, and
  only the operators it handles) as it is (`makePastOnly_past`).
-/
import Proof.Compiler.Normalize
import Proof.Compiler.Clause

namespace EnfflashVerified
open Efc

mutual
/-- The formula is past-only, of the operators `makePastOnly` handles. -/
def Past : Enf.TF → Bool
  | .mk f _ => PastF f

def PastF : Efc.Form Efc.TVar Unit → Bool
  | .TT | .FF | .eqConst .. | .pred .. => true
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .once _ f | .historically _ f | .label _ f => Past f
  | .and _ fs | .or _ fs => PastL fs
  | .imp _ f g | .since _ _ f g => Past f && Past g
  | _ => false

def PastL : List Enf.TF → Bool
  | [] => true
  | f :: fs => Past f && PastL fs
end

mutual
theorem makePastOnly_past : ∀ (f : Enf.TF), Past f = true → ∀ p, Enf.makePastOnly p f = .ok f
  | .mk f u, h, p => by
    cases u
    simp only [Past] at h
    simp only [Enf.makePastOnly]
    exact makePastOnlyF_past f h p

theorem makePastOnlyF_past : ∀ (f : Efc.Form Efc.TVar Unit), PastF f = true → ∀ p,
    Enf.makePastOnlyF p f = .ok (.mk f ())
  | .TT, _, p => rfl
  | .FF, _, p => rfl
  | .eqConst _ _, _, p => rfl
  | .pred _ _, _, p => rfl
  | .neg f, h, p => by
    simp only [PastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .exists x f, h, p => by
    simp only [PastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .forall x f, h, p => by
    simp only [PastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .prev i f, h, p => by
    simp only [PastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .once i f, h, p => by
    simp only [PastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .historically i f, h, p => by
    simp only [PastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .label s f, h, p => by
    simp only [PastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .and s fs, h, p => by
    simp only [PastF] at h
    simp [Enf.makePastOnlyF, makePastOnlyL_past fs h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .or s fs, h, p => by
    simp only [PastF] at h
    simp [Enf.makePastOnlyF, makePastOnlyL_past fs h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .imp s f g, h, p => by
    simp only [PastF, Bool.and_eq_true] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h.1, makePastOnly_past g h.2, Enf.mkF, bind, Except.bind,
      pure, Except.pure]
  | .since s i f g, h, p => by
    simp only [PastF, Bool.and_eq_true] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h.1, makePastOnly_past g h.2, Enf.mkF, bind, Except.bind,
      pure, Except.pure]
  | .pred' .., h, _ | .flet .., h, _ | .flet' .., h, _ | .agg .., h, _ | .top .., h, _ | .next .., h, _
  | .eventually .., h, _ | .always .., h, _ | .until .., h, _ | .type .., h, _ => by simp [PastF] at h

theorem makePastOnlyL_past : ∀ (fs : List Enf.TF), PastL fs = true → ∀ p, Enf.makePastOnlyL p fs = .ok fs
  | [], _, p => rfl
  | f :: fs, h, p => by
    simp only [PastL, Bool.and_eq_true] at h
    simp [Enf.makePastOnlyL, makePastOnly_past f h.1, makePastOnlyL_past fs h.2, bind, Except.bind, pure,
      Except.pure]
end

end EnfflashVerified

namespace EnfflashVerified
open Paper Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- **Where a let's formula holds, so does the trigger of its definition** (`typeLet`'s
    `.now` switch: the formula normalized, and its filter made past-only, which a past-only
    filter is already). -/
theorem now_trigger (hN : DomOk N) {ctx : Enf.Ctx} {m : Enf.LetMap} {vars : Option (List Efc.TVar)}
    {g0 : Enf.TF} {tr : Enf.Trigger} (hok : Ok (S := S) N g0)
    (hn : Enf.normalizeTrigger ctx m vars (Enf.Trigger.make g0) true = .possible [tr])
    (hpast : Past tr.filter = true) {f' : Enf.TF} (hmp : Enf.makePastOnly true tr.filter = .ok f')
    (σ : Str S.voc.toSignature) (v : Val S.voc) (i : ℕ) (hs : T (S := S) N g0 σ v i) :
    THolds N σ v i { tr with filter := f' } := by
  rw [makePastOnly_past _ hpast true] at hmp
  cases hmp
  have hok0 : TOk (S := S) N (Enf.Trigger.make g0) := ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hok⟩
  have h := ((normalize_iff hN hok0 hn).2 σ v i).2 ⟨.inl rfl, hs⟩
  exact h

end EnfflashVerified
