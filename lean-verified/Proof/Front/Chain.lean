/-
  **The front end's chain** (C4): `lformulaChecked` gives lets and a formula whose `□` closure,
  on structures without let events, implies the formula given.
-/
import Proof.Front.PullMain
import Proof.Front.Pass
import Proof.Front.Checked
import Proof.Front.AlphaTr

namespace EnfflashVerified.Front
open Paper Logic Efc

theorem ok_bind' {ε α β : Type} (a : α) (k : α → Except ε β) : (Except.ok a >>= k) = k a := rfl
theorem err_bind_ne {ε α β : Type} (e : ε) (k : α → Except ε β) (b : β) : (Except.error e >>= k) ≠ .ok b := by
  intro h; cases h
theorem throw_bind_ne {α β : Type} (e : String) (k : α → Except String β) (b : β) :
    ((throw e : Except String α) >>= k) ≠ .ok b := by
  intro h; cases h
theorem throw_ne {α : Type} (e : String) (b : α) : (throw e : Except String α) ≠ .ok b := by
  intro h; cases h

/-- What `frontChecks` checked. -/
theorem frontChecks_spec {m : Bool} {f : TyFormula} (h : frontChecks false m f = .ok ()) :
    oneTypeEach f = true ∧ ∃ f2 f5, convertVars (pushNegs true f) = .ok f2 ∧ passOk (pushNegs true f) f2 = true ∧
      passOk f2 ((convertLets [] f2).run' []) = true ∧
      passOk ((convertLets [] f2).run' []) (dropDeadParams [] ((convertLets [] f2).run' [])) = true ∧
      unrollLet m [] (dropDeadParams [] ((convertLets [] f2).run' [])) = .ok f5 ∧
      passOk (dropDeadParams [] ((convertLets [] f2).run' [])) f5 = true ∧ oneTypeEach f5 = true ∧
      passOk (pushQuants [] f5) (acSimplify (simplify (pushQuants [] f5))) = true ∧
      pullChecks false (acSimplify (simplify (pushQuants [] f5))) = .ok () := by
  unfold frontChecks at h
  dsimp only at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h0
  refine ⟨by simpa using h0, ?_⟩
  rw [pure_bind] at h
  cases hc : convertVars (pushNegs true f) with
  | error e => rw [hc] at h; exact absurd h (err_bind_ne _ _ _)
  | ok f2 =>
  rw [hc, ok_bind'] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h1
  rw [pure_bind] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h2
  rw [pure_bind] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h3
  rw [pure_bind] at h
  cases hu : unrollLet m [] (dropDeadParams [] ((convertLets [] f2).run' [])) with
  | error e => rw [hu] at h; exact absurd h (err_bind_ne _ _ _)
  | ok f5 =>
  rw [hu, ok_bind'] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h4
  rw [pure_bind] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h5
  rw [pure_bind] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h6
  rw [pure_bind] at h
  simp only [Bool.not_eq_true'] at h1 h2 h3 h4 h5 h6
  exact ⟨f2, f5, rfl, by simpa using h1, by simpa using h2, by simpa using h3, hu, by simpa using h4,
    by simpa using h5, by simpa using h6, h⟩

theorem run'_ok {α : Type} {x : PM TVar α} {a : α} (h : x.run' 0 = .ok a) : ∃ n', x 0 = .ok (a, n') := by
  have e : x.run' 0 = Except.map Prod.fst (x 0) := rfl
  rw [e] at h
  cases hx : x 0 with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; cases h; exact ⟨p.2, rfl⟩

/-- What `pullChecks` checked. -/
theorem pullChecks_spec {f7 : TyFormula} (h : pullChecks false f7 = .ok ()) :
    F.hasPrime f7 = false ∧ F.hasAgg f7 = false ∧ oneTypeEach f7 = true ∧ fv f7 = [] ∧
    ∃ lets g n', pullLetsF (1000 + 16 * height f7) false [] f7 0 = .ok ((lets, g), n') ∧
      (pullLets false [] f7).run' 0 = .ok (lets, g) ∧
      F.fletCount f7 = (lets.filter (·.enftype.isSome)).length ∧ (lets.map (·.name)).Nodup ∧
      (∀ d ∈ lets, d.name ∉ F.freeEv f7) ∧ passOk g (acSimplify g) = true ∧
      ∀ d ∈ lets, passOk d.body (acSimplify d.body) = true := by
  unfold pullChecks at h
  dsimp only at h
  rw [if_neg (by decide), pure_bind] at h
  by_cases h0 : F.hasPrime f7 = true
  · rw [if_pos h0] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h0, pure_bind] at h
  by_cases h1 : F.hasAgg f7 = true
  · rw [if_pos h1] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h1, pure_bind] at h
  by_cases h2 : (!oneTypeEach f7) = true
  · rw [if_pos h2] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h2, pure_bind] at h
  by_cases h3 : (!(fv f7).isEmpty) = true
  · rw [if_pos h3] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h3, pure_bind] at h
  cases hp : (pullLets false [] f7).run' 0 with
  | error e => rw [hp] at h; exact absurd h (err_bind_ne _ _ _)
  | ok r =>
  obtain ⟨lets, g⟩ := r
  rw [hp, ok_bind'] at h
  dsimp only at h
  by_cases h4 : (F.fletCount f7 != (List.filter (fun x => x.enftype.isSome) lets).length) = true
  · rw [if_pos h4] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h4, pure_bind] at h
  by_cases h5 : (!nodupB (lets.map (·.name))) = true
  · rw [if_pos h5] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h5, pure_bind] at h
  by_cases h6 : lets.any (fun d => (F.freeEv f7).contains d.name) = true
  · rw [if_pos h6] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h6, pure_bind] at h
  by_cases h7 : (!passOk g (acSimplify g)) = true
  · rw [if_pos h7] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h7, pure_bind] at h
  by_cases h8 : (!(lets.all fun d => passOk d.body (acSimplify d.body))) = true
  · rw [if_pos h8] at h; exact absurd h (throw_ne _ _)
  rw [if_neg h8] at h
  obtain ⟨n', hn⟩ := run'_ok hp
  refine ⟨by simpa using h0, by simpa using h1, by simpa using h2, ?_, lets, g, n', hn, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [List.isEmpty_iff] using h3
  · simpa using h4
  · exact nodupB_nodup _ (by simpa using h5)
  · intro d hd hm
    exact h6 (List.any_eq_true.2 ⟨d, hd, by simpa using hm⟩)
  · simpa using h7
  · simpa [List.all_eq_true] using h8

/-- What `lformula` gives, from the formulas `frontChecks` saw. -/
theorem lformula_spec {m : Bool} {f : TyFormula} {lf : LFormula TVar} (h : lformula false m f = .ok lf)
    {f2 f5 : TyFormula} (h2 : convertVars (pushNegs true f) = .ok f2)
    (h5 : unrollLet m [] (dropDeadParams [] ((convertLets [] f2).run' [])) = .ok f5)
    {lets : List (LetDef TVar)} {g : TyFormula}
    (hp : (pullLets false [] (acSimplify (simplify (pushQuants [] f5)))).run' 0 = .ok (lets, g)) :
    lf.lets = lets.map (fun le => { le with body := acSimplify le.body }) ∧ lf.formula = stripAlways (acSimplify g) := by
  unfold lformula at h
  simp only [h2, ok_bind'] at h
  simp only [h5, ok_bind'] at h
  simp only [hp, ok_bind'] at h
  have h' := Except.ok.inj h
  subst h'
  exact ⟨rfl, rfl⟩

end EnfflashVerified.Front
