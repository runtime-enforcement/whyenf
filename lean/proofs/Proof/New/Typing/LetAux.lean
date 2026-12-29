/-
  **The solutions of a LET's formula** (for C11 and D4): `typeLetAuxSols` ends well for a formula of the shape `Sh`; if the formula can be caused
  (suppressed) by `TyD`, there is a solution whose clauses are those of `Δ`, behind the request for the LET, with a constraint as `CC` wants it and the
  two bounds for the LET.
-/
import Proof.New.Typing.ByD
import Proof.New.Typing.D1
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf AuxAll AuxRules
namespace GuardKeep
variable [AuxRules.CC]

/-- Among `v` there is a solution for causing (`t = cau`) or suppressing the LET `e(args)`, made from clauses `cs` of `Δ`. -/
def LetSol (m : LetMap) (G : String → Prop) (e : String) (args : List TT) (t : Enftype) (u : Kind) (D W : Nat → TVar → Prop) (Δ : List DC) (v : Sols) : Prop :=
  ∃ sols cs c d, v = .possible sols ∧ (cs.map (guardLetClause e args t), Constr.acSimplify (.conj [c, .geq e t, .leq e t]), d) ∈ sols ∧
    CC.C c ∧ InvC m G u D W cs ∧ Mat m Δ cs

theorem let_aux {ctx : Ctx} {m : LetMap} {K : Caps} {A P : String → Prop} {ld : LetD}
    (h21 : quantStep ctx m true = quantStepC ctx m true) (hK : Names ctx m K)
    (hz : ∀ x : TVar, Shape.TOk (dummyForVar x)) (hP : ∀ n, A n → P n ∧ EF.reservedName n = false)
    (hs : ∀ e, A e → m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p)
    (sh : Shape.Sh A ld.body) {st : St} (hI : HeldAll.Inv ctx m P st) :
    ∃ cau sup pC pS st', typeLetAuxSols ctx m ld st = .ok ((cau, sup, pC, pS), st') ∧ HeldAll.Inv ctx m P st' ∧
      (∀ u D W Δ, TyD K true u ld.body D W Δ → LetSol m K.G ld.name (ld.args.map fun (v, _) => dummyVar v) .cau u D W Δ cau) ∧
      (∀ u D W Δ, TyD K false u ld.body D W Δ → LetSol m K.G ld.name (ld.args.map fun (v, _) => dummyVar v) .sup u D W Δ sup) := by
  have hT := Shape.total (P := P) hz hP hs _ ld.body (Nat.lt_succ_self _) sh
  have p1 : Pol true Enftype.cau := by first | exact .inl rfl | exact .inr rfl
  have p2 : Pol false Enftype.sup := rfl
  obtain ⟨v1, s1, a1, i1, x1, b1, c1⟩ := exact_held hT true _ p1 st hI
  obtain ⟨v2, s2, a2, i2, x2, b2, c2⟩ := exact_held hT false _ p2 s1 i1
  have r1 := replay_all p1 hz hP hs sh hI a1
  have r2 := replay_all p2 hz hP hs sh i1 a2
  have one : ∀ {b : Bool} {t : Enftype} {v : Sols} {s0 s' : St} {u D W Δ}, Pol b t → (∀ cs d, InT v cs d → replay (At ctx s'.held) m t ld.body d = some cs) →
      (∀ d, By ctx m b ld.body d → ∃ cs d', In v cs d' ∧ er d' = d) → TyD K b u ld.body D W Δ →
      LetSol m K.G ld.name (ld.args.map fun (v, _) => dummyVar v) t u D W Δ ((v.map (fixSols m)).map (·.map fun s =>
        (s.1.map (guardLetClause ld.name (ld.args.map fun (v, _) => dummyVar v) t), Constr.acSimplify (.conj [s.2.1, .geq ld.name t, .leq ld.name t]), s.2.2))) := by
    intro b t v s0 s' u D W Δ ht hr hd ty
    obtain ⟨d, h1, h2⟩ := by_ofD h21 hK ty
    obtain ⟨cs, d', hi, he⟩ := hd d h1
    have h3 := h2 t ht _ _ _ he (hr cs d' hi.triv)
    obtain ⟨sols, c, rfl, hm, hC⟩ := hi
    refine ⟨_, fixC m cs, c, d', rfl, ?_, hC, inv_ren hK.ren h3.1, h3.2.fix⟩
    refine List.mem_map.2 ⟨(fixC m cs, c, d'), ?_, rfl⟩
    have e : fixC m cs = cs.map (EnfflashVerified.renCl m) := EnfflashVerified.fixSols_one m cs _ _
    rw [e]
    exact List.mem_map.2 ⟨(cs, c, d'), hm, rfl⟩
  refine ⟨_, _, { b := ctx.b, allowTable := ctx.allowTable, held := s1.held, m, t := .cau, body := ld.body },
    { b := ctx.b, allowTable := ctx.allowTable, held := s2.held, m, t := .sup, body := ld.body }, s2, ?_, i2,
    fun u D W Δ ty => one (s0 := st) p1 (fun cs d h => (b1 cs d h).1 s1.held (List.Subset.refl _)) c1 ty,
    fun u D W Δ ty => one (s0 := s1) p2 (fun cs d h => (b2 cs d h).1 s2.held (List.Subset.refl _)) c2 ty⟩
  unfold typeLetAuxSols
  have q1 : replaySols { ctx with held := s1.held } m Enftype.cau ld.body v1 = .ok v1 := r1
  have q2 : replaySols { ctx with held := s2.held } m Enftype.sup ld.body v2 = .ok v2 := r2
  simp only [bind, StateT.bind, a1, a2, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, liftE, StateT.lift, q1, q2]
end GuardKeep
