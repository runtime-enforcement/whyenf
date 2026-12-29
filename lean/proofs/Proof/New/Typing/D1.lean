/-
  **D1, joined**: what the paper's rules type (`Ty`) and the front end hands over (`Sh`): `aux` gives solutions, `replaySols` gives them back, one of them
  is the one of the rules, and the constraint of that one has exactly one answer, which the types `v` meet.
-/
import Proof.New.Typing.Typed
import Proof.New.Typing.Solve1
set_option linter.unusedVariables false
open Efc Efc.Enf AuxAll AuxRules
namespace GuardKeep

mutual
theorem plain_of {A} : ∀ f : TF, Shape.Sh A f → f.plain = true
  | .mk f u, h => by
    rw [Shape.sh_mk] at h
    rw [F.plain]
    cases f with
    | TT | FF | eqConst | pred => rfl
    | neg f | label _ f | once _ f | prev _ f | historically _ f | next _ f => rw [Form.plain]; exact plain_of f h
    | «exists» x f => rw [Form.plain]; exact plain_of f h.2
    | eventually _ f => rw [Form.plain]; exact plain_of f h.2
    | and _ fs | or _ fs => rw [Form.plain]; exact plain_ofL fs h.2
    | imp _ f g => rw [Form.plain, plain_of f h.2.1, plain_of g h.2.2]; rfl
    | since _ _ f g => rw [Form.plain, plain_of f h.1, plain_of g h.2]; rfl
    | _ => exact h.elim
theorem plain_ofL {A} : ∀ fs : List TF, Shape.ShL A fs → F.plainList fs = true
  | [], _ => rfl
  | f :: fs, h => by simp only [Shape.ShL] at h; rw [F.plainList, plain_of f h.1, plain_ofL fs h.2]; rfl
end

theorem mapM_same {α : Type} {f : α → Except String α} : ∀ {l : List α}, (∀ a ∈ l, f a = .ok a) → l.mapM f = .ok l
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (.head _), mapM_same (l := l) fun x hx => h x (.tail _ hx)]; rfl

/-- `replaySols` gives back the solutions of `aux`. -/
theorem replay_all {ctx : Ctx} {m : LetMap} {A P : String → Prop} {t b f} (ht : Pol b t)
    (hz : ∀ x : TVar, Shape.TOk (dummyForVar x)) (hP : ∀ n, A n → P n ∧ EF.reservedName n = false)
    (hs : ∀ e, A e → m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p) (sh : Shape.Sh A f)
    {st : St} (hI : HeldAll.Inv ctx m P st) {v st'} (h : aux ctx m t f st = .ok (v, st')) :
    replaySols { ctx with held := st'.held } m t f v = .ok v := by
  letI := CC.trivial
  obtain ⟨v1, s1, h1, -, -, h2, -⟩ := exact_held (Shape.total (P := P) hz hP hs _ f (Nat.lt_succ_self _) sh) b t ht st hI
  rw [h1] at h; cases h
  cases v with
  | impossible e => rfl
  | possible sols =>
    unfold replaySols
    dsimp only
    rw [plain_of f sh]
    have : ∀ s ∈ sols, replay { ctx with held := st'.held } m t f s.2.2 = some s.1 := fun s hs =>
      (h2 s.1 s.2.2 ⟨sols, s.2.1, rfl, hs, True.intro⟩).1 st'.held (List.Subset.refl _)
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    refine (congrArg (· >>= fun s => pure (Verdict.possible s)) (mapM_same (l := sols) fun s hs => ?_)).trans rfl
    simp only [this s hs, bne_self_eq_false, Bool.false_eq_true, if_false]
    rfl

/-- **D1.** `v`: the types of events and lets. -/
theorem solved {v : String → Enftype} {ctx : Ctx} {m : LetMap} {K : Caps} {A P : String → Prop} {u f D W}
    (hb : Sat.EtEq) (h21 : quantStep ctx m true = quantStepC ctx m true) (hK : @Names (Sat.ccP v) ctx m K)
    (hz : ∀ x : TVar, Shape.TOk (dummyForVar x)) (hP : ∀ n, A n → P n ∧ EF.reservedName n = false)
    (hs : ∀ e, A e → m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p)
    (ty : Ty K true u f D W) (sh : Shape.Sh A f) :
    ∃ sols st, aux ctx m .cau f {} = .ok (.possible sols, st) ∧
      replaySols { ctx with held := st.held } m .cau f (.possible sols) = .ok (.possible sols) ∧
      ∃ cs c d s, (cs, c, d) ∈ sols ∧ Constr.solve (Constr.acSimplify c) = [s] ∧ Sat.Fits v s ∧ InvC K.G u D W cs := by
  letI := Sat.ccP v
  obtain ⟨sols, st, h1, cs, c, d, h2, hC, -, -, h3⟩ := aux_of h21 hK hz hP hs ty sh
  obtain ⟨s, h4, h5⟩ := Sat.solve_one hb hC.1 hC.2
  exact ⟨sols, st, h1, replay_all (b := true) (by first | exact .inl rfl | exact .inr rfl) hz hP hs sh inv_empty h1, cs, c, d, s, h2, h4, h5, h3⟩
end GuardKeep
