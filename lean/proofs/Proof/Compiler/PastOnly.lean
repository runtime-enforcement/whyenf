/-
  `makePastOnly` leaves a past-only formula (no `NEXT`, `UNTIL`, `EVENTUALLY` or `ALWAYS`, and
  only the operators it handles) as it is (`makePastOnly_past`).
-/
import Proof.Compiler.Normalize
import Proof.Compiler.Clause

namespace EnfflashVerified
open Efc

/-- `Past` is the compiler's `isPast`: the formula is past-only, of the operators
    `makePastOnly` handles. -/
abbrev Past := Enf.isPast
abbrev PastF := Enf.isPastF
abbrev PastL := Enf.isPastL

mutual
theorem makePastOnly_past : ∀ (f : Enf.TF), Past f = true → ∀ p, Enf.makePastOnly p f = .ok f
  | .mk f u, h, p => by
    cases u
    simp only [Past, Enf.isPast] at h
    simp only [Enf.makePastOnly]
    exact makePastOnlyF_past f h p

theorem makePastOnlyF_past : ∀ (f : Efc.Form Efc.TVar Unit), PastF f = true → ∀ p,
    Enf.makePastOnlyF p f = .ok (.mk f ())
  | .TT, _, p => rfl
  | .FF, _, p => rfl
  | .eqConst _ _, _, p => rfl
  | .pred _ _, _, p => rfl
  | .neg f, h, p => by
    simp only [PastF, Enf.isPastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .exists x f, h, p => by
    simp only [PastF, Enf.isPastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .forall x f, h, p => by
    simp only [PastF, Enf.isPastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .prev i f, h, p => by
    simp only [PastF, Enf.isPastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .once i f, h, p => by
    simp only [PastF, Enf.isPastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .historically i f, h, p => by
    simp only [PastF, Enf.isPastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .label s f, h, p => by
    simp only [PastF, Enf.isPastF] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .and s fs, h, p => by
    simp only [PastF, Enf.isPastF] at h
    simp [Enf.makePastOnlyF, makePastOnlyL_past fs h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .or s fs, h, p => by
    simp only [PastF, Enf.isPastF] at h
    simp [Enf.makePastOnlyF, makePastOnlyL_past fs h, Enf.mkF, bind, Except.bind, pure, Except.pure]
  | .imp s f g, h, p => by
    simp only [PastF, Enf.isPastF, Bool.and_eq_true] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h.1, makePastOnly_past g h.2, Enf.mkF, bind, Except.bind,
      pure, Except.pure]
  | .since s i f g, h, p => by
    simp only [PastF, Enf.isPastF, Bool.and_eq_true] at h
    simp [Enf.makePastOnlyF, makePastOnly_past f h.1, makePastOnly_past g h.2, Enf.mkF, bind, Except.bind,
      pure, Except.pure]
  | .pred' .., h, _ | .flet .., h, _ | .flet' .., h, _ | .agg .., h, _ | .top .., h, _ | .next .., h, _
  | .eventually .., h, _ | .always .., h, _ | .until .., h, _ | .type .., h, _ => by simp [PastF, Enf.isPastF] at h

theorem makePastOnlyL_past : ∀ (fs : List Enf.TF), PastL fs = true → ∀ p, Enf.makePastOnlyL p fs = .ok fs
  | [], _, p => rfl
  | f :: fs, h, p => by
    simp only [PastL, Enf.isPastL, Bool.and_eq_true] at h
    simp [Enf.makePastOnlyL, makePastOnly_past f h.1, makePastOnlyL_past fs h.2, bind, Except.bind, pure,
      Except.pure]
end

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- **Where a let's formula holds, so does the trigger of its definition** (`typeLet`'s
    `.now` switch: the formula normalized, and its filter made past-only, which a past-only
    filter is already). -/
theorem now_trigger (hN : DomOk N) {ctx : Enf.Ctx} {m : Enf.LetMap} {vars : Option (List Efc.TVar)}
    {g0 : Enf.TF} {tr : Enf.Trigger} (hok : Ok (S := S) N g0)
    (hn : Enf.normalizeTrigger ctx m vars (Enf.Trigger.make g0) true = .possible [tr])
    (hpast : Past tr.filter = true) {f' : Enf.TF} (hmp : Enf.makePastOnly true tr.filter = .ok f')
    (σ : Draft.Str S.voc) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) (hs : T (S := S) N g0 σ v i) :
    THolds N σ v i { tr with filter := f' } := by
  rw [makePastOnly_past _ hpast true] at hmp
  cases hmp
  have hok0 : TOk (S := S) N (Enf.Trigger.make g0) := ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hok⟩
  have h := ((normalize_iff hN hok0 hn).2 σ v i).2 ⟨.inl rfl, hs⟩
  exact h

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

theorem stripExists_ex (x : Efc.TVar) (g : Enf.TF) (u : Unit) :
    Enf.stripExists (.mk (.exists x g) u) = Enf.stripExists g := by
  simp only [Enf.stripExists, Efc.allExists]
  rcases h : (Efc.allExists g).2 with _ | ⟨f, fs⟩
  · simp
  · simp [List.getLast?_cons]

theorem stripExists_other (f : Efc.Form Efc.TVar Unit) (u : Unit) (h : ∀ x g, f ≠ .exists x g) :
    Enf.stripExists (.mk f u) = .mk f u ∧ (Efc.allExists (.mk f u)).1 = [] := by
  cases f <;> first | exact absurd rfl (h _ _) | simp [Enf.stripExists, Efc.allExists]

/-- **A model of a formula extends to one of the formula without its leading existentials**,
    changing only the variables they bind. -/
theorem strip_sat : ∀ (f : Enf.TF) {φ : UFormula S.voc}, formula N f = some φ →
    ∃ φ0, formula N (Enf.stripExists f) = some φ0 ∧ ∀ (σ : Draft.Str S.voc) v i, φ.sat σ v i →
      ∃ v', (∀ y, y ∉ (Efc.allExists f).1.map N.var → v' y = v y) ∧ φ0.sat σ v' i
  | .mk (.exists x g) u, φ, h => by
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φg, hg, rfl⟩ := h
    obtain ⟨φ0, h0, hs⟩ := strip_sat g hg
    refine ⟨φ0, by rw [stripExists_ex]; exact h0, fun σ v i ⟨d, hd⟩ => ?_⟩
    obtain ⟨v', hag, hs'⟩ := hs σ _ i hd
    refine ⟨v', fun y hy => ?_, hs'⟩
    simp only [Efc.allExists, List.map_cons, List.mem_cons, not_or] at hy
    rw [hag y hy.2]
    simp [Val.upd, hy.1]
  | .mk (.TT) u, φ, h | .mk .FF u, φ, h | .mk (.eqConst ..) u, φ, h | .mk (.pred ..) u, φ, h
  | .mk (.pred' ..) u, φ, h | .mk (.flet ..) u, φ, h | .mk (.flet' ..) u, φ, h | .mk (.agg ..) u, φ, h
  | .mk (.top ..) u, φ, h | .mk (.neg ..) u, φ, h | .mk (.and ..) u, φ, h | .mk (.or ..) u, φ, h
  | .mk (.imp ..) u, φ, h | .mk (.forall ..) u, φ, h | .mk (.prev ..) u, φ, h | .mk (.next ..) u, φ, h
  | .mk (.once ..) u, φ, h | .mk (.eventually ..) u, φ, h | .mk (.historically ..) u, φ, h
  | .mk (.always ..) u, φ, h | .mk (.since ..) u, φ, h | .mk (.until ..) u, φ, h | .mk (.type ..) u, φ, h
  | .mk (.label ..) u, φ, h => by
    refine ⟨φ, ?_, fun σ v i hs => ⟨v, fun _ _ => rfl, hs⟩⟩
    simp only [Enf.stripExists, Efc.allExists, List.getLast?_nil, Option.getD_none]
    exact h

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- **The existential closure of a formula** (`compileLets`' `lift`): a model of it is one of the
    formula changed on the closed variables, and conversely where they have values. -/
theorem existsFold_sat : ∀ (zs : List Efc.TVar) (f : Enf.TF) {φ : UFormula S.voc}, formula N f = some φ →
    ∃ ψ, formula N (zs.foldr (fun x f => Enf.mkF (.exists x f)) f) = some ψ ∧ ∀ (σ : Draft.Str S.voc) i,
      (∀ v, ψ.sat σ v i → ∃ v', (∀ y, y ∉ zs.map N.var → v' y = v y) ∧ φ.sat σ v' i) ∧
      (∀ v, φ.sat σ v i → ψ.sat σ v i)
  | [], f, φ, h => ⟨φ, h, fun σ i => ⟨fun v hs => ⟨v, fun _ _ => rfl, hs⟩, fun v hs => hs⟩⟩
  | z :: zs, f, φ, h => by
    obtain ⟨ψ, hψ, hs⟩ := existsFold_sat zs f h
    refine ⟨.ex (N.var z) ψ, ?_, fun σ i => ⟨fun v ⟨d, hd⟩ => ?_, fun v hφ => ?_⟩⟩
    · simp only [List.foldr_cons, Enf.mkF, formula, form, Option.bind_eq_bind]
      simp only [Enf.mkF] at hψ; rw [hψ]; rfl
    · obtain ⟨v', hag, hφ'⟩ := (hs σ i).1 _ hd
      refine ⟨v', fun y hy => ?_, hφ'⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hy
      rw [hag y hy.2]
      simp [Function.update, hy.1]
    · refine ⟨v (N.var z), ?_⟩
      rw [Function.update_eq_self]
      exact (hs σ i).2 v hφ

end EnfflashVerified
