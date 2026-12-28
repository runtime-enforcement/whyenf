/-
  **The formula has a meaning** (`formula_exists`): if its intervals are in seconds and not
  empty (`F.secsOk`, a check of the fragment), its translation exists; if it has no free
  variable (`Efc.fv f0 = []`, another), the translation is closed (`formula_closed`).
-/
import Proof.Front.Unroll

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

theorem seconds_eq (s : Efc.Span) : seconds s = s.secs? := by cases s <;> rfl

theorem interval_isSome {i : Efc.Interval} (h : i.secsOk = true) : (interval i).isSome := by
  cases i with
  | B a b =>
    simp only [Efc.Interval.secsOk] at h
    simp only [interval, seconds_eq]
    cases ha : a.secs? <;> cases hb : b.secs? <;> simp_all
  | U a =>
    simp only [Efc.Interval.secsOk] at h
    simp only [interval, seconds_eq]
    cases ha : a.secs? <;> simp_all

section
variable {ν V : Type} {S : EnfflashCore.Sem V} (N : Names ν V)

theorem interval_some {i : Efc.Interval} (h : i.secsOk = true) : ∃ I, interval i = some I :=
  Option.isSome_iff_exists.1 (interval_isSome h)

mutual
theorem formula_some_secs : ∀ (f : Efc.F ν Unit), F.secsOk f = true → ∃ φ, formula (S := S) N f = some φ
  | .mk f _, h => by rw [F.secsOk] at h; exact form_some_secs f h

theorem form_some_secs : ∀ (f : Efc.Form ν Unit), Form.secsOk f = true → ∃ φ, form (S := S) N f = some φ
  | .TT, _ => ⟨_, rfl⟩
  | .FF, _ => ⟨_, rfl⟩
  | .eqConst .., _ => ⟨_, rfl⟩
  | .pred .., _ => ⟨_, rfl⟩
  | .pred' .., _ => ⟨_, rfl⟩
  | .flet _ _ _ f g, h | .flet' _ _ _ f g, h => by
    simp only [Form.secsOk, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := formula_some_secs f h.1; obtain ⟨b, hb⟩ := formula_some_secs g h.2
    simp [form, ha, hb]
  | .agg _ _ _ _ f, h | .top _ _ _ _ f, h | .neg f, h | .exists _ f, h | .forall _ f, h => by
    simp only [Form.secsOk] at h
    obtain ⟨a, ha⟩ := formula_some_secs f h
    simp [form, ha]
  | .type f _, h | .label _ f, h => by
    simp only [Form.secsOk] at h
    obtain ⟨a, ha⟩ := formula_some_secs f h
    simp [form, ha]
  | .prev i f, h | .next i f, h | .once i f, h | .eventually i f, h | .historically i f, h
  | .always i f, h => by
    simp only [Form.secsOk, Bool.and_eq_true] at h
    obtain ⟨I, hI⟩ := interval_some h.1; obtain ⟨a, ha⟩ := formula_some_secs f h.2
    simp [form, ha, hI]
  | .since _ i f g, h | .until _ i f g, h => by
    simp only [Form.secsOk, Bool.and_eq_true] at h
    obtain ⟨I, hI⟩ := interval_some h.1.1; obtain ⟨a, ha⟩ := formula_some_secs f h.1.2
    obtain ⟨b, hb⟩ := formula_some_secs g h.2
    simp [form, ha, hb, hI]
  | .imp _ f g, h => by
    simp only [Form.secsOk, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := formula_some_secs f h.1; obtain ⟨b, hb⟩ := formula_some_secs g h.2
    simp [form, ha, hb]
  | .and _ fs, h => by
    simp only [Form.secsOk] at h
    obtain ⟨a, ha⟩ := conj_some_secs fs h
    simp [form, ha]
  | .or _ fs, h => by
    simp only [Form.secsOk] at h
    obtain ⟨a, ha⟩ := disj_some_secs fs h
    simp [form, ha]

theorem conj_some_secs : ∀ (fs : List (Efc.F ν Unit)), F.secsOkL fs = true → ∃ φ, conj (S := S) N fs = some φ
  | [], _ => ⟨_, rfl⟩
  | [f], h => by
    simp only [F.secsOkL, Bool.and_true] at h
    obtain ⟨a, ha⟩ := formula_some_secs f h; simp [conj, ha]
  | f :: g :: fs, h => by
    simp only [F.secsOkL, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := formula_some_secs f h.1
    obtain ⟨b, hb⟩ := conj_some_secs (g :: fs) (by simp only [F.secsOkL, Bool.and_eq_true]; exact h.2)
    simp [conj, ha, hb]

theorem disj_some_secs : ∀ (fs : List (Efc.F ν Unit)), F.secsOkL fs = true → ∃ φ, disj (S := S) N fs = some φ
  | [], _ => ⟨_, rfl⟩
  | [f], h => by
    simp only [F.secsOkL, Bool.and_true] at h
    obtain ⟨a, ha⟩ := formula_some_secs f h; simp [disj, ha]
  | f :: g :: fs, h => by
    simp only [F.secsOkL, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := formula_some_secs f h.1
    obtain ⟨b, hb⟩ := disj_some_secs (g :: fs) (by simp only [F.secsOkL, Bool.and_eq_true]; exact h.2)
    simp [disj, ha, hb]
end
end

/-- **The translation of a closed formula is closed.** -/
theorem formula_closed {V : Type} {S : EnfflashCore.Sem V} (N : Names String V) {f0 : TyFormula}
    (hc : Efc.fv f0 = []) {φ : UFormula S.voc} (hφ : formula (Front.liftN N) f0 = some φ) : φ.fv = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx, -⟩ := Front.formula_efv (N := Front.liftN N) (fun a b e => by
    show N.var a.1 = N.var b.1; rw [show a.1 = b.1 from e]) f0 hφ y hy
  rw [hc] at hx; cases hx

end EnfflashVerified
