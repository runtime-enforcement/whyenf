/-
  **`typeLet` ends well for a LET that has what it needs** (C11, one step). `LetOkD`: what the paper asks of the LET, with the chosen clauses `ΔC`, `ΔS`; `ShB`: the shape
  of a LET's body (an aggregation, or a table, only at its top). `let_step`: no error, nothing unguarded, the LET has its switch if its rows are read,
  and a solution for each type that it is used with.
-/
import Proof.New.Typing.LetAux
import Proof.New.Typing.Trig
import Proof.New.Typing.State
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
open Efc Efc.Enf AuxAll AuxRules AtomsOf
namespace GuardKeep

/-- The shape of a LET's body. -/
def ShB (A : String → Prop) (body : TF) : Prop :=
  match (stripExists body).form with
  | .agg _ _ _ _ f | .top _ _ _ _ f | .once _ f | .prev _ f => Shape.Sh A f
  | .since _ _ f g => Shape.Sh A f ∧ Shape.Sh A g
  | _ => Shape.Sh A body

/-- `f` guards each of its free variables with polarity `p`, and has the shape `N p`. -/
def Guards (K : Caps) (p : Bool) (f : TF) : Prop := (∀ x ∈ fv f, V K.G x p f) ∧ N p f

/-- What a LET needs whose rows are read (`cG`), that is caused (`cC`) or suppressed (`cS`). -/
def LetOkD (K : Caps) (cG cC cS : Prop) (args : List TVar) (body : TF) (ΔC ΔS : List DC) : Prop :=
  match (stripExists body).form with
  | .since _ i f g => (∀ x, x ∈ fv f ∨ x ∈ fv g → V K.G x false f ∧ V K.G x true g) ∧ N false f ∧ N true g ∧
      (cC → i.hasZero = true ∧ ∃ u D W, TyD K true u g D W ΔC) ∧
      (cS → ∃ Δ1 Δ2, ΔS = Δ1 ++ Δ2 ∧ (∃ D W, TyD K false false f D W Δ1) ∧ (i.hasZero = true → ∃ D W, TyD K false false g D W Δ2) ∧ (i.hasZero = false → Δ2 = []))
  | .once i f => Guards K true f ∧ (cC → i.hasZero = true ∧ ∃ u D W, TyD K true u f D W ΔC) ∧ ¬ cS
  | .prev _ f | .agg _ _ _ _ f | .top _ _ _ _ f => Guards K true f ∧ ¬ cC ∧ ¬ cS
  | _ =>
    let g := stripExists body
    (∀ x ∈ fv g, x ∉ args → V K.G x true g) ∧ N true g ∧ (cG ∨ cC ∨ cS → ∀ a ∈ args, V K.G a true g) ∧
    (cC → ∃ u D W, TyD K true u body D W ΔC) ∧ (cS → ∃ D W, TyD K false false body D W ΔS)

/-- The constraints of a LET's solutions before their tags. -/
inductive Cst [CC] (e : String) (t : Enftype) : Constr → Prop
  | one {c} : CC.C c → Cst e t (Constr.acSimplify (.conj [c, .geq e t, .leq e t]))
  | two {a b} : Cst e t a → Cst e t b → Cst e t (Constr.acSimplify (.conj [a, b]))

/-- The clauses of a LET's solutions: their effects are those of `Δ`, with the request `Cau_e`, `Sup_e` and the LET itself as further conditions. -/
def LetMat (m : LetMap) (e : String) (args : List TT) (t : Enftype) (Δ : List DC) (cs : List Clause) : Prop :=
  ∀ cl ∈ cs, ∀ ef ∈ cl.effects, ∃ d ∈ Δ, EM m ef d.eff ∧
    TA (fun n ts => AC m d.cond n ts ∨ ts = args ∧ (n = e ∨ n = if Enftype.isCausable t then s!"Cau_{e}" else s!"Sup_{e}")) cl.trigger ∧
    -- the LET itself is only in the filter
    ∀ g ∈ cl.trigger.guards, AllA (fun n ts => AC m d.cond n ts ∨ ts = args ∧ n = if Enftype.isCausable t then s!"Cau_{e}" else s!"Sup_{e}") g

/-- The columns of an aggregation or a table. -/
def resOf (body : TF) : List String := match (stripExists body).form with
  | .agg rv _ _ _ _ => [rv.1]
  | .top results _ _ _ _ => results.map (·.1)
  | _ => []

/-- Where the values of the LET's rows come from: the guards are atoms of its formula, and the results its columns. -/
def Src (m : LetMap) (body : TF) (ld : LetD) : Prop :=
  ∀ t rs, letSource ld = some (t, rs) → (∀ g ∈ t.guards, AllA (AC m body) g) ∧ rs = resOf body

/-- Among `w` there is a solution for the LET `e` with the type `t`. -/
def Sols4 [CC] (m : LetMap) (e : String) (args : List TT) (t : Enftype) (Δ : List DC) (w : Sols) : Prop :=
  ∃ sols cs c d, w = .possible sols ∧ (cs, c, d) ∈ sols ∧ Cst e t c ∧ LetMat m e args t Δ cs

section
variable [CC] {ctx : Ctx} {m : LetMap}

theorem LetMat.sub {e args t Δ Δ' cs} (h : LetMat m e args t Δ cs) (hs : ∀ d ∈ Δ, d ∈ Δ') : LetMat m e args t Δ' cs := fun cl hc ef he =>
  let ⟨d, h1, h2⟩ := h cl hc ef he; ⟨d, hs d h1, h2⟩

theorem mat_guard {e args t Δ cs} (h : Mat m Δ cs) : LetMat m e args t Δ (cs.map (guardLetClause e args t)) := by
  intro cl hc ef he
  obtain ⟨c, h0, rfl⟩ := List.mem_map.1 hc
  obtain ⟨d, h1, h2, h3, h4⟩ := h c h0 ef he
  have hg : HA (fun n ts => AC m d.cond n ts ∨ ts = args ∧ n = if Enftype.isCausable t then s!"Cau_{e}" else s!"Sup_{e}")
      (mkF (.pred (if Enftype.isCausable t then s!"Cau_{e}" else s!"Sup_{e}") args)) := gf_mk.2 (gparts.2 (.inr ⟨rfl, rfl⟩))
  have k : ∀ κ ∈ (guardLetClause e args t c).trigger.guards,
      AllA (fun n ts => AC m d.cond n ts ∨ ts = args ∧ n = if Enftype.isCausable t then s!"Cau_{e}" else s!"Sup_{e}") κ := by
    intro κ hκ
    simp only [guardLetClause] at hκ
    split at hκ
    · rw [List.mem_singleton.1 hκ]; exact gl_cons.2 ⟨hg, fun _ h => nomatch h⟩
    · obtain ⟨κ0, h5, rfl⟩ := List.mem_map.1 hκ
      exact gl_cons.2 ⟨hg, ha_monoL (fun _ _ h => .inl h) _ (h4 κ0 h5)⟩
  exact ⟨d, h1, h2, ⟨ha_mono (fun _ _ h => .inl h) _ h3, fun κ hκ => ha_monoL (fun _ _ h => h.imp_right fun h => ⟨h.1, .inr h.2⟩) _ (k κ hκ)⟩, k⟩

theorem LetSol.up {G e args t u D W Δ w} (h : LetSol m G e args t u D W Δ w) : Sols4 m e args t Δ w := by
  obtain ⟨sols, cs, c, d, rfl, h1, h2, -, h3⟩ := h
  exact ⟨_, _, _, _, rfl, h1, .one h2, mat_guard h3⟩

/-- `f` adds the LET itself, or its negation, to the conditions. -/
theorem Sols4.filter {e args t Δ w} {x : TF} (h : Sols4 m e args t Δ w) (hx : ∀ {P : String → List TT → Prop}, P e args → HA P x) :
    Sols4 m e args t Δ (w.map (withFilter fun flt => andN [flt, x])) := by
  obtain ⟨sols, cs, c, d, rfl, h1, h2, h3⟩ := h
  refine ⟨_, _, c, d, rfl, List.mem_map.2 ⟨(cs, c, d), h1, rfl⟩, h2, fun cl hc ef he => ?_⟩
  obtain ⟨cl0, h0, rfl⟩ := List.mem_map.1 hc
  obtain ⟨δ, h4, h5, ⟨h6, h7⟩, h8⟩ := h3 cl0 h0 ef he
  exact ⟨δ, h4, h5, ⟨gac _ (gf_mk.2 (gparts.2 (gl_cons.2 ⟨h6, gl_cons.2 ⟨hx (.inr ⟨rfl, .inl rfl⟩), fun _ h => nomatch h⟩⟩))), h7⟩, h8⟩

theorem Sols4.conj {e args t Δ Δ' w w'} (h : Sols4 m e args t Δ w) (h' : Sols4 m e args t Δ' w') :
    Sols4 m e args t (Δ ++ Δ') (Verdict.conj mergeClausesConstr w w') := by
  obtain ⟨sols, cs, c, d, rfl, h1, h2, h3⟩ := h
  obtain ⟨sols', cs', c', d', rfl, h1', h2', h3'⟩ := h'
  refine ⟨_, cs ++ cs', _, .all [d, d'], rfl, List.mem_map.2 ⟨[(cs, c, d), (cs', c', d')], mem_cartesian.2 (.cons h1 (.cons h1' .nil)), ?_⟩,
    .two h2 h2', fun cl hc => (List.mem_append.1 hc).elim (h3.sub (fun _ => List.mem_append_left _) cl) (h3'.sub (fun _ => List.mem_append_right _) cl)⟩
  simp

theorem norm_total (h21 : P21) {p : Bool} {t : Trigger} (h : Tok p t) (vs : Option (List TVar)) :
    (∃ e, normalizeTrigger ctx m vs t p = .impossible e) ∨ ∃ t', normalizeTrigger ctx m vs t p = .possible [t'] ∧ Tok p t' := by
  unfold normalizeTrigger
  dsimp only
  generalize vs.getD (triggerVars t) = l
  induction l with
  | nil => exact .inr ⟨t, rfl, h⟩
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases ih with ⟨e, h1⟩ | ⟨t1, h1, h2⟩
    · exact .inl ⟨e, by rw [h1]⟩
    · rw [h1]
      dsimp only
      split
      · exact .inl ⟨_, rfl⟩
      · rw [h21]
        cases e : pullGuardC ctx m y p t1 with
        | none => exact .inl ⟨_, rfl⟩
        | some t2 => exact .inr ⟨t2, rfl, (pull_le' h2 e).1⟩

/-- Normalizing a trigger adds no atoms. -/
theorem norm_ta (h21 : P21) {P : String → List TT → Prop} {p : Bool} {t : Trigger} (h : TA P t) {vs : Option (List TVar)} {t'}
    (e : normalizeTrigger ctx m vs t p = .possible [t']) : TA P t' := by
  unfold normalizeTrigger at e
  dsimp only at e
  generalize vs.getD (triggerVars t) = l at e
  induction l generalizing t' with
  | nil => cases e; exact h
  | cons y l ih =>
    rw [List.foldr_cons] at e
    split at e
    · rename_i t1 h1
      split at e
      · cases e
      · rw [h21] at e
        split at e
        · cases e
        · rename_i t2 h2; cases e; exact ta_pullC (ih h1) h2
    · rename_i h1; exact (h1 _ e).elim

theorem strip_all' {P : String → List TT → Prop} : ∀ (f : TF), HA P f → ∀ g ∈ (allExists f).2, HA P g
  | .mk form i, h, g, hg => by
    cases form with
    | «exists» x f =>
      have h : HA P f := gparts.1 (gf_mk.1 h)
      simp only [allExists] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact h
      · exact strip_all' f h g hg
    | _ => simp [allExists] at hg
/-- The atoms below the quantifiers are atoms of the formula. -/
theorem strip_self {f : TF} : HA (AC m f) (stripExists f) := by
  unfold stripExists
  cases e : (allExists f).2.getLast? with
  | none => exact ac_self
  | some g => exact strip_all' f ac_self g (List.mem_of_getLast? e)

theorem ta_make {P : String → List TT → Prop} {f : TF} (h : HA P f) : TA P (Trigger.make f) := ⟨h, fun _ h => nomatch h⟩

theorem tok_make {p : Bool} {f : TF} (h : N p f) : Tok p (Trigger.make f) := ⟨h, fun _ h => nomatch h⟩

theorem guards_norm (h21 : P21) {K : Caps} (hK : Names ctx m K) {p : Bool} {f : TF} (h : Guards K p f) :
    ∃ t', normalizeTrigger ctx m none (Trigger.make f) p = .possible [t'] ∧ Tok p t' := by
  have hq : ∀ y ∈ (none : Option (List TVar)).getD (triggerVars (Trigger.make f)), Q (Gq m ctx.allowTable) y p (Trigger.make f) := fun y hy => by
    refine .inl (v_mono (fun r hr => hK.g r hr) _ _ (h.1 y ?_))
    simpa [triggerVars, Trigger.make, EnfflashVerified.Front.mem_setOfList] using hy
  obtain ⟨t', h1, h2⟩ := norm_ready h21 (tok_make h.2) none hq
  exact ⟨t', h1, h2.1⟩

/-- `typeLetAux` ends well. -/
theorem let_full (h21 : P21) {K : Caps} (hK : Names ctx m K) {A P : String → Prop} {ld : LetD}
    (hz : ∀ x : TVar, Shape.TOk (dummyForVar x)) (hP : ∀ n, A n → P n ∧ EF.reservedName n = false)
    (hs : ∀ e, A e → m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p)
    (sh : Shape.Sh A ld.body) {p : Bool} {t : Trigger} (ht : Tok p t) {st : St} (hI : HeldAll.Inv ctx m P st) :
    ∃ cau sup pos neg pC pS st', typeLetAux ctx m ld t st = .ok ((cau, sup, pos, neg, pC, pS), st') ∧ HeldAll.Inv ctx m P st' ∧
      (Keeps.Ok ctx st → Keeps.Ok ctx st') ∧ pos.guards = t.guards ∧
      (∀ u D W Δ, TyD K true u ld.body D W Δ → Sols4 m ld.name (ld.args.map fun (v, _) => dummyVar v) .cau Δ cau) ∧
      (∀ u D W Δ, TyD K false u ld.body D W Δ → Sols4 m ld.name (ld.args.map fun (v, _) => dummyVar v) .sup Δ sup) := by
  obtain ⟨cau, sup, pC, pS, st', h1, h2, h3, h4⟩ := let_aux (h21.quant) hK hz hP hs sh hI
  obtain ⟨g1, e1⟩ := past_ok _ _ true ht.n
  obtain ⟨g2, e2⟩ := past_ok _ _ false ht.n
  have hu : Keeps.Ok ctx st → Keeps.Ok ctx st' := fun h => (Keeps.auxSols (I := Keeps.Ok ctx) Keeps.ok_next _ _ _ h h1).1
  refine ⟨cau, sup, { t with filter := g1 }, if mkF g1.form == mkF g2.form then none else some { t with filter := g2 }, pC, pS, st', ?_, h2, hu, rfl, fun u D W Δ ty => (h3 u D W Δ ty).up, fun u D W Δ ty => (h4 u D W Δ ty).up⟩
  unfold typeLetAux
  simp only [bind, StateT.bind, h1, Except.bind, liftE, StateT.lift, e1, e2, pure, StateT.pure, Except.pure]

/-- What a step of the typing gives for the LET. -/
structure Step (ctx : Ctx) (m : LetMap) (ld ld' : LetD) (cG cC cS : Prop) (ΔC ΔS : List DC) : Prop where
  nm : ld'.name = ld.name
  ar : ld'.args = ld.args
  bd : ld'.body = ld.body
  src : ld.switchPos = none → Src m ld.body ld'
  row : cG ∨ cC ∨ cS → ld'.switchPos.isSome = true
  cau : cC → Sols4 m ld.name (ld.args.map fun (v, _) => dummyVar v) .cau ΔC ld'.cauSols
  sup : cS → Sols4 m ld.name (ld.args.map fun (v, _) => dummyVar v) .sup ΔS ld'.supSols

macro "steps" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, recipe, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, $l,*])

theorem at_form {body f : TF} {form : Form TVar Unit} (hf : (stripExists body).form = form)
    (h : ∀ {P : String → List TT → Prop}, Pt P form → HA P f := by exact fun h => h) : HA (AC m body) f :=
  h (hf ▸ gparts.1 (gf_form.2 strip_self))

/-- **One LET.** -/
theorem let_step (h21 : P21) {K : Caps} (hK : Names ctx m K) {A P : String → Prop} {ld : LetD} {cG cC cS : Prop} {ΔC ΔS : List DC}
    (hz : ∀ x : TVar, Shape.TOk (dummyForVar x)) (hP : ∀ n, A n → P n ∧ EF.reservedName n = false)
    (hs : ∀ e, A e → m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p)
    (sh : ShB A ld.body) (ok : LetOkD K cG cC cS (ld.args.map (·.1)) ld.body ΔC ΔS) {st : St} (hI : HeldAll.Inv ctx m P st) :
    ∃ ld' st', typeLet ctx m [] ld st = .ok ((m.set ld.name ld', []), st') ∧ HeldAll.Inv ctx m P st' ∧ (Keeps.Ok ctx st → Keeps.Ok ctx st') ∧
      Step ctx m ld ld' cG cC cS ΔC ΔS := by
  unfold ShB at sh
  unfold LetOkD at ok
  -- the forms with rows only
  split at sh
  · rename_i rv op term groups f hf
    rw [hf] at ok
    obtain ⟨ok, nc, ns⟩ := ok
    obtain ⟨t, h1, ht⟩ := guards_norm h21 hK ok
    obtain ⟨cau, sup, pos, neg, pC, pS, st1, h2, i2, u2, gs, -, -⟩ := let_full (ld := { ld with body := f }) h21 hK hz hP hs sh ht hI
    refine ⟨{ ld with switchPos := some (.agg { op, term, groups, result := (rv, rv.2), incremental := detectIncrementalOnce m op f } pos) },
      { st1 with aggReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, none, ld.body) :: st1.aggReplays }, ?_, i2, u2,
      ⟨rfl, rfl, rfl, fun _ t rs e => by simp only [letSource, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨by rw [gs]; exact (norm_ta h21 (ta_make (at_form hf)) h1).2, by simp [resOf, hf]⟩, fun _ => rfl, fun h => (nc h).elim, fun h => (ns h).elim⟩⟩
    unfold typeLet
    rw [hf]
    steps [h1, h2]
  · rename_i results fn targs groups f hf
    rw [hf] at ok
    obtain ⟨ok, nc, ns⟩ := ok
    obtain ⟨t, h1, ht⟩ := guards_norm h21 hK ok
    obtain ⟨cau, sup, pos, neg, pC, pS, st1, h2, i2, u2, gs, -, -⟩ := let_full (ld := { ld with body := f }) h21 hK hz hP hs sh ht hI
    refine ⟨{ ld with switchPos := some (.top { fn, args := targs, groups, results := results.map fun v => (v, v.2) } pos) },
      { st1 with aggReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, none, ld.body) :: st1.aggReplays }, ?_, i2, u2,
      ⟨rfl, rfl, rfl, fun _ t rs e => by simp only [letSource, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨by rw [gs]; exact (norm_ta h21 (ta_make (at_form hf)) h1).2, by simp [resOf, hf]⟩, fun _ => rfl, fun h => (nc h).elim, fun h => (ns h).elim⟩⟩
    unfold typeLet
    rw [hf]
    steps [h1, h2]
  · rename_i i f hf
    rw [hf] at ok
    obtain ⟨ok, oc, ns⟩ := ok
    obtain ⟨t, h1, ht⟩ := guards_norm h21 hK ok
    obtain ⟨cau, sup, pos, neg, pC, pS, st1, h2, i2, u2, gs, c2, -⟩ := let_full (ld := { ld with body := f }) h21 hK hz hP hs sh ht hI
    refine ⟨{ ld with cauSols := if i.hasZero then cau else .impossible (.formula (some "once") (stripExists ld.body) Enftype.cau),
                      switchPos := some (.once i pos), switchNeg := neg.map .now },
      { st1 with recipes := (ld.name ++ "#cau", { «name» := ld.name, args := ld.args, parts := [pC], extra := none }) :: st1.recipes,
                 tableReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, none, ld.body) :: st1.tableReplays }, ?_, i2, u2,
      ⟨rfl, rfl, rfl, fun _ t rs e => by simp only [letSource, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨by rw [gs]; exact (norm_ta h21 (ta_make (at_form hf)) h1).2, by simp [resOf, hf]⟩, fun _ => rfl, fun h => ?_, fun h => (ns h).elim⟩⟩
    · unfold typeLet
      rw [hf]
      steps [h1, h2]
    · obtain ⟨hz0, u, D, W, ty⟩ := oc h
      simp only [hz0, if_true]
      exact c2 u D W ΔC ty
  · rename_i i f hf
    rw [hf] at ok
    obtain ⟨ok, nc, ns⟩ := ok
    obtain ⟨t, h1, ht⟩ := guards_norm h21 hK ok
    obtain ⟨cau, sup, pos, neg, pC, pS, st1, h2, i2, u2, gs, -, -⟩ := let_full (ld := { ld with body := f }) h21 hK hz hP hs sh ht hI
    refine ⟨{ ld with switchPos := some (.prev i pos) },
      { st1 with tableReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, none, ld.body) :: st1.tableReplays }, ?_, i2, u2,
      ⟨rfl, rfl, rfl, fun _ t rs e => by simp [letSource] at e, fun _ => rfl, fun h => (nc h).elim, fun h => (ns h).elim⟩⟩
    unfold typeLet
    rw [hf]
    steps [h1, h2]
  · rename_i s i f g hf
    rw [hf] at ok
    obtain ⟨okv, okf, okg, oc, os⟩ := ok
    obtain ⟨tf, h1, ht⟩ := guards_norm h21 hK ⟨fun x hx => (okv x (.inl hx)).1, okf⟩
    obtain ⟨tg, h1', ht'⟩ := guards_norm h21 hK ⟨fun x hx => (okv x (.inr hx)).2, okg⟩
    obtain ⟨cauF, supF, posF, negF', pCF, pSF, st1, h2, i2, u2, -, -, s2⟩ := let_full (ld := { ld with body := f }) h21 hK hz hP hs sh.1 ht hI
    obtain ⟨cauG, supG, posG, negG', pCG, pSG, st2, h3, i3, u3, gs, c3, s3⟩ := let_full (ld := { ld with body := g }) h21 hK hz hP hs sh.2 ht' i2
    have hp : ∀ {P : String → List TT → Prop}, P ld.name (ld.args.map fun (v, _) => dummyVar v) → HA P (mkF (.pred ld.name (ld.args.map fun (v, _) => dummyVar v))) :=
      fun h => gf_mk.2 (gparts.2 h)
    have hn : ∀ {P : String → List TT → Prop}, P ld.name (ld.args.map fun (v, _) => dummyVar v) → HA P (negF (mkF (.pred ld.name (ld.args.map fun (v, _) => dummyVar v)))) :=
      fun h => gf_mk.2 (gparts.2 (hp h))
    cases z : i.hasZero with
    | true =>
      refine ⟨?l_0, ?s_0, ?a_0, ?b_0, ?c_0, ⟨?d1_0, ?d2_0, ?d3_0, ?e_0, fun _ => ?d4_0, fun h => ?d5_0, fun h => ?d6_0⟩⟩
      case a_0 =>
        unfold typeLet
        rw [hf]
        steps [h1, h1', h2, h3, z, if_true]
        rfl
      case b_0 => exact i3
      case c_0 => exact fun h => u3 (u2 h)
      case d1_0 => rfl
      case d2_0 => rfl
      case d3_0 => rfl
      case e_0 =>
        intro _ t rs e
        simp only [letSource, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        exact ⟨by rw [gs]; exact (norm_ta h21 (ta_make (at_form hf fun h => h.2)) h1').2, by simp [resOf, hf]⟩
      case d4_0 => rfl
      case d5_0 =>
        obtain ⟨-, u, D, W, ty⟩ := oc h
        exact (c3 u D W ΔC ty).filter hn
      case d6_0 =>
        obtain ⟨Δ1, Δ2, rfl, ⟨D, W, ty⟩, h4, -⟩ := os h
        obtain ⟨D', W', ty'⟩ := h4 z
        exact ((s2 _ D W Δ1 ty).conj (s3 _ D' W' Δ2 ty')).filter hp
    | false =>
      refine ⟨?l_1, ?s_1, ?a_1, ?b_1, ?c_1, ⟨?d1_1, ?d2_1, ?d3_1, ?e_1, fun _ => ?d4_1, fun h => ?d5_1, fun h => ?d6_1⟩⟩
      case a_1 =>
        unfold typeLet
        rw [hf]
        steps [h1, h1', h2, h3, z, if_false, Bool.false_eq_true]
        rfl
      case b_1 => exact i3
      case c_1 => exact fun h => u3 (u2 h)
      case d1_1 => rfl
      case d2_1 => rfl
      case d3_1 => rfl
      case e_1 =>
        intro _ t rs e
        simp only [letSource, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        exact ⟨by rw [gs]; exact (norm_ta h21 (ta_make (at_form hf fun h => h.2)) h1').2, by simp [resOf, hf]⟩
      case d4_1 => rfl
      case d5_1 =>
        exact absurd ((oc h).1.symm.trans z) (by decide)
      case d6_1 =>
        obtain ⟨Δ1, Δ2, rfl, ⟨D, W, ty⟩, h4, -⟩ := os h
        obtain ⟨sols, cs, c, d, a1, a2, a3, a4⟩ := (s2 _ D W Δ1 ty).filter hp
        exact ⟨sols, cs, c, d, a1, a2, a3, a4.sub fun _ => List.mem_append_left _⟩
  · rename_i n1 n2 n3 n4 n5
    split at ok
    · exact (n5 _ _ _ _ ‹_›).elim
    · exact (n3 _ _ ‹_›).elim
    · exact (n4 _ _ ‹_›).elim
    · exact (n1 _ _ _ _ _ ‹_›).elim
    · exact (n2 _ _ _ _ _ ‹_›).elim
    dsimp only at ok
    obtain ⟨gv, gn, ga, oc, os⟩ := ok
    have tk := tok_make gn
    generalize hv : setUnion (fv (stripExists ld.body)) (setOfList (ld.args.map (·.1))) = vars
    have hmem : ∀ y, y ∈ vars ↔ y ∈ fv (stripExists ld.body) ∨ y ∈ ld.args.map (·.1) := fun y => by
      rw [← hv, EnfflashVerified.Front.mem_setUnion, EnfflashVerified.Front.mem_setOfList]
    have hgq : ∀ y, V K.G y true (stripExists ld.body) → Q (Gq m ctx.allowTable) y true (Trigger.make (stripExists ld.body)) :=
      fun y hy => .inl (v_mono (fun r hr => hK.g r hr) _ _ hy)
    rcases norm_total (ctx := ctx) (m := m) h21 tk (some vars) with ⟨e, h1⟩ | ⟨t, h1, ht⟩
    · have nG : ¬ (cG ∨ cC ∨ cS) := fun h => by
        obtain ⟨t, h2, -⟩ := norm_ready (ctx := ctx) (m := m) h21 tk (some vars) fun y hy => hgq y (by
          by_cases ha : y ∈ ld.args.map (·.1)
          · exact ga h y ha
          · exact gv y (((hmem y).1 hy).resolve_right ha) ha)
        rw [h1] at h2; cases h2
      have hb := best_ready (ctx := ctx) (m := m) h21 tk (some vars)
      have hun : (((fv (stripExists ld.body)).filter (!(setOfList (ld.args.map (·.1))).contains ·)).filter
          (!(setOfList ((normalizeTriggerBestEffort ctx m (some vars) (Trigger.make (stripExists ld.body)) true).guards.flatten.flatMap fv)).contains ·)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
        have ha : y ∉ ld.args.map (·.1) := fun h => by
          rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, EnfflashVerified.Front.mem_setOfList] at hy2; exact hy2 h
        obtain ⟨h2, h3⟩ := hb.2 y ((hmem y).2 (.inl hy1)) (hgq y (gv y hy1 ha))
        obtain ⟨κ, hκ⟩ := List.exists_mem_of_ne_nil _ h2
        obtain ⟨g, hg, h4⟩ := h3 κ hκ
        rw [Bool.not_eq_true, Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_iff, EnfflashVerified.Front.mem_setOfList]
        exact List.mem_flatMap.2 ⟨g, List.mem_flatten.2 ⟨κ, hκ, hg⟩, v_fv (hb.1.leaf κ hκ g hg) h4⟩
      refine ⟨{ ld with filterTrigger := some (normalizeTriggerBestEffort ctx m (some vars) (Trigger.make (stripExists ld.body)) true) },
        { st with nowReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m.set ld.name { ld with filterTrigger := some (normalizeTriggerBestEffort ctx m (some vars) (Trigger.make (stripExists ld.body)) true) }, some vars, ld.body) :: st.nowReplays }, ?_, hI, fun h => h,
        ⟨rfl, rfl, rfl, fun hs t rs e => (by simp [letSource, hs] at e), fun h => (nG h).elim, fun h => (nG (.inr (.inl h))).elim, fun h => (nG (.inr (.inr h))).elim⟩⟩
      unfold typeLet
      cases hf : (stripExists ld.body).form <;>
        (first | exact (n5 _ _ _ _ hf).elim | exact (n3 _ _ hf).elim | exact (n4 _ _ hf).elim | exact (n1 _ _ _ _ _ hf).elim | exact (n2 _ _ _ _ _ hf).elim | (steps [hv, h1, hun, List.isEmpty_nil, Bool.not_true, if_false, Bool.false_eq_true]))
    · obtain ⟨cau, sup, pos, neg, pC, pS, st1, h2, i2, u2, gs, c2, s2⟩ := let_full (ld := ld) h21 hK hz hP hs sh ht
        (st := { st with nowReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, some vars, ld.body) :: st.nowReplays }) hI
      refine ⟨{ ld with cauSols := cau, supSols := sup, switchPos := some (.now pos), switchNeg := neg.map .now },
        { st1 with recipes := (ld.name ++ "#sup", { «name» := ld.name, args := ld.args, parts := [pS], extra := none }) ::
            (ld.name ++ "#cau", { «name» := ld.name, args := ld.args, parts := [pC], extra := none }) :: st1.recipes }, ?a_2, ?b_2, ?c_2, ⟨?d1_2, ?d2_2, ?d3_2, ?e_2, fun _ => ?d4_2, fun h => ?d5_2, fun h => ?d6_2⟩⟩
      case a_2 =>
        unfold typeLet
        cases hf : (stripExists ld.body).form <;>
          (first | exact (n5 _ _ _ _ hf).elim | exact (n3 _ _ hf).elim | exact (n4 _ _ hf).elim | exact (n1 _ _ _ _ _ hf).elim | exact (n2 _ _ _ _ _ hf).elim | (steps [hv, h1, h2]))
      case b_2 => exact i2
      case c_2 => exact u2
      case d1_2 => rfl
      case d2_2 => rfl
      case d3_2 => rfl
      case e_2 =>
        intro _ t rs e
        simp only [letSource, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        refine ⟨by rw [gs]; exact (norm_ta h21 (ta_make strip_self) h1).2, ?_⟩
        unfold resOf
        split
        · exact (n1 _ _ _ _ _ ‹_›).elim
        · exact (n2 _ _ _ _ _ ‹_›).elim
        · rfl
      case d4_2 => rfl
      case d5_2 =>
        obtain ⟨u, D, W, ty⟩ := oc h; exact c2 u D W ΔC ty
      case d6_2 =>
        obtain ⟨D, W, ty⟩ := os h; exact s2 _ D W ΔS ty
end
end GuardKeep
