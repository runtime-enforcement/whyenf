import Proof.Compiler.RuleRef
import Proof.Compiler.RuleChain
import Proof.Compiler.Checked
import Proof.Front.Pols
import Proof.New.Checks.ProgramNames
import Proof.New.EnfNames
import Efc.Fragment

/-! **Check 18 of `Fragment.checks`**: every rule causes a causable event of the signature or an
obligation, or suppresses a suppressable event. `replay` makes only such effects, and the compiler
and the loader keep the event and the action of a rule. -/

namespace EnfflashVerified.Checks
open Efc Efc.Enf EnfflashVerified.EnfNames

/-- `T` holds of the name, the action (`true`: to cause) and the arguments of the effect. -/
def EffOf (T : String → Bool → List TT → Prop) (e : Effect) : Prop := ∀ n c, EF.effTarget e = some (n, c) → T n c (EF.effectTerms e)
def ClsOf (T : String → Bool → List TT → Prop) (cs : List Clause) : Prop := ∀ cl ∈ cs, ∀ e ∈ cl.effects, EffOf T e
def OptOf (T : String → Bool → List TT → Prop) (o : Option (List Clause)) : Prop := ∀ cs, o = some cs → ClsOf T cs

/-- The effect causes an obligation or a causable event of the signature, or suppresses a
    suppressable one; an event of the signature is no name of the map `m`. -/
def Allowed (sg : Efc.Sig) (m : LetMap) (n : String) (c : Bool) (_ : List TT) : Prop :=
  (c = true ∧ Arity.isInternal n = true) ∨
    (m.find n = none ∧ Arity.sigEvWith sg n (if c then Enftype.isCausable else Enftype.isSuppressable) = true)
def EffOk (sg : Efc.Sig) (m : LetMap) (e : Effect) : Prop := EffOf (Allowed sg m) e

variable {sg : Efc.Sig} {m : LetMap} {T : String → Bool → List TT → Prop}

theorem optOf_none : OptOf T none := fun _ h => by cases h

theorem optOf_some {cs : List Clause} (h : ClsOf T cs) : OptOf T (some cs) := fun _ h' => by cases h'; exact h

theorem optOf_map {o : Option (List Clause)} {g : List Clause → List Clause} (h : OptOf T o)
    (hg : ∀ cs, ClsOf T cs → ClsOf T (g cs)) : OptOf T (o.map g) := fun cs hcs => by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hcs
  exact hg _ (h _ ha)

theorem optOf_bind {o : Option (List Clause)} {g : List Clause → Option (List Clause)} (h : OptOf T o)
    (hg : ∀ cs, ClsOf T cs → OptOf T (g cs)) : OptOf T (o.bind g) := fun cs hcs => by
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 hcs
  exact hg _ (h _ ha) _ hb

theorem clsOf_filter (f : TF → TF) {cs : List Clause} (h : ClsOf T cs) : ClsOf T (filterCls f cs) := by
  intro cl hcl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
  exact h c hc

theorem clsOf_label (s : String) {cs : List Clause} (h : ClsOf T cs) :
    ClsOf T (cs.map fun cl => { cl with labels := s :: cl.labels }) := by
  intro cl hcl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
  exact h c hc

theorem clsOf_empty (t : Trigger) (ls : List String) : ClsOf T [{ trigger := t, effects := [], labels := ls }] := by
  intro cl hcl e he
  rw [List.mem_singleton] at hcl; subst hcl; cases he

theorem clsOf_one {t : Trigger} {e : Effect} {ls : List String} (h : EffOf T e) :
    ClsOf T [{ trigger := t, effects := [e], labels := ls }] := by
  intro cl hcl e' he
  rw [List.mem_singleton] at hcl; subst hcl; rw [List.mem_singleton] at he; subst he; exact h

/-- A name with the prefix of an obligation stays one when `_pos` or `_neg` is added. -/
theorem fix_internal (pol : Bool) {n : String} (h : Arity.isInternal n = true) :
    Arity.isInternal (fixPredicateNames m pol n) = true := by
  unfold fixPredicateNames
  split
  · simp only [Arity.isInternal, Bool.or_eq_true, String.startsWith_string_iff, String.toList_append] at h ⊢
    exact h.imp (fun h => h.trans (List.prefix_append _ _)) (fun h => h.trans (List.prefix_append _ _))
  · exact h

theorem fix_plain (pol : Bool) {n : String} (h : m.find n = none) : fixPredicateNames m pol n = n := by
  unfold fixPredicateNames; rw [h]

/-- `T` holds of a name with `_pos` or `_neg` if it does of the name. -/
def FixOf (m : LetMap) (T : String → Bool → List TT → Prop) : Prop := ∀ pol n c ts, T n c ts → T (fixPredicateNames m pol n) c ts

theorem allowed_fix : FixOf m (Allowed sg m) := fun pol n c ts h => by
  rcases h with ⟨hc, hi⟩ | ⟨hm, hs⟩
  · exact .inl ⟨hc, fix_internal _ hi⟩
  · rw [fix_plain _ hm]; exact .inr ⟨hm, hs⟩

theorem effOf_fix (hT : FixOf m T) {e : Effect} (h : EffOf T e) : EffOf T (Effect.mapPredicate (fixPredicateNames m) e) := by
  intro n c hn
  cases e <;> simp only [Effect.mapPredicate, EF.effTarget, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hn <;>
    (obtain ⟨rfl, rfl⟩ := hn; exact hT _ _ _ _ (h _ _ rfl))

theorem clsOf_fix (hT : FixOf m T) {cs : List Clause} {c : Constr} {d : Deriv} (h : ClsOf T cs) :
    ClsOf T ((fixSols m [(cs, c, d)]).flatMap (·.1)) := by
  intro cl hcl e he
  simp only [fixSols, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hcl
  obtain ⟨c0, hc0, rfl⟩ := hcl
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  exact effOf_fix hT (h c0 hc0 e0 he0)

theorem option_mapM_mem {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by simp at h; subst h; cases hy
  | x :: xs, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨y0, h0, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys0, h1, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [pure, Option.some.injEq] at h; subst h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, .head _, h0⟩
    · obtain ⟨z, hz, h⟩ := option_mapM_mem h1 y hy
      exact ⟨z, .tail _ hz, h⟩

theorem except_mapM_mem {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys)
    {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  have h2 := mapM_except_forall₂ h
  clear h
  induction h2 with
  | nil => cases hy
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, .head _, h1⟩
    · obtain ⟨z, hz, h⟩ := ih hy
      exact ⟨z, .tail _ hz, h⟩

theorem optOf_quant (ctx : Ctx) (p : Bool) (x : TVar) {cs : List Clause} (h : ClsOf T cs) :
    OptOf T (quantCls ctx m p x cs) := by
  intro cs' h' cl' hcl'
  obtain ⟨cl, hcl, hf⟩ := option_mapM_mem h' cl' hcl'
  split at hf
  · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact h cl hcl
  · cases hf

theorem effOf_event {i : Efc.Interval} {hd : Option Held} {e e' : Effect} (h : EffOf T e)
    (he : Effect.eventualize i hd e = .ok e') : EffOf T e' := by
  cases e <;> simp only [Effect.eventualize, Except.ok.injEq, reduceCtorEq] at he <;> (subst he; exact h)

theorem effOf_next {is : List Efc.Interval} {e e' : Effect} (h : EffOf T e)
    (he : Effect.nextize is e = .ok e') : EffOf T e' := by
  cases e <;> simp only [Effect.nextize, Except.ok.injEq, reduceCtorEq] at he <;> (subst he; exact h)

theorem optOf_ev (i : Efc.Interval) (hd : Option Held) (co : Bool) {cs : List Clause} (h : ClsOf T cs) :
    OptOf T (evCls i hd co cs) := by
  intro cs' h' cl' hcl' e' he'
  obtain ⟨cl, hcl, hf⟩ := option_mapM_mem h' cl' hcl'
  simp only [] at hf
  repeat' split at hf
  all_goals first
    | (cases hf; done)
    | (rename_i effects heq
       cases hf
       obtain ⟨e, he, h1⟩ := except_mapM_mem heq he'
       exact effOf_event (h cl hcl e he) h1)

theorem optAll_mem {α : Type} : ∀ {xs : List (Option α)} {ys : List α}, optAll xs = some ys → ∀ y ∈ ys, some y ∈ xs := by
  intro xs
  induction xs with
  | nil => intro ys h y hy; simp [optAll] at h; subst h; cases hy
  | cons x xs ih =>
    intro ys h y hy
    cases x with
    | none => simp [optAll] at h
    | some x =>
      unfold optAll at h
      rw [List.mapM_cons] at h
      obtain ⟨x0, h0, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.1 h
      cases h0; cases h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .head _
      · exact .tail _ (ih hz y hy)

theorem optOf_next (is : List Efc.Interval) {cs : List Clause} (h : ClsOf T cs) : OptOf T (nextCls is cs) := by
  intro cs' h'
  unfold nextCls at h'
  split at h'
  · rename_i c1 _ _ heq
    cases h'
    unfold nextClauses at heq
    simp only [List.filterMapM_cons, List.filterMapM_nil] at heq
    obtain ⟨o, h1, h2⟩ := except_bind_ok heq
    obtain ⟨cls, h3, h4⟩ := except_bind_ok h1
    cases h4
    intro cl' hcl' e' he'
    cases ho : optAll cls with
    | none => rw [ho] at h2; cases h2
    | some ys =>
    rw [ho] at h2
    cases h2
    obtain ⟨cl, hcl, hf⟩ := except_mapM_mem h3 (optAll_mem ho cl' hcl')
    repeat' split at hf
    all_goals first
      | cases hf
      | (obtain ⟨es, h5, h6⟩ := except_bind_ok hf
         cases h6
         obtain ⟨e, he, h7⟩ := except_mapM_mem h5 he'
         exact effOf_next (h cl hcl e he) h7)
  · cases h'

theorem internal_app {p : String} (hp : p = "Cau_" ∨ p = "Sup_") (x : String) : Arity.isInternal (p ++ x) = true := by
  simp only [Arity.isInternal, Bool.or_eq_true, String.startsWith_string_iff, String.toList_append]
  rcases hp with rfl | rfl
  · exact .inl (List.prefix_append _ _)
  · exact .inr (List.prefix_append _ _)

theorem sigEv_of {e : String} {et : Enftype} {ok : Enftype → Bool} (h : sigEnftype sg e = .ok et) (hk : ok et = true) :
    Arity.sigEvWith sg e ok = true := by
  unfold sigEnftype at h
  obtain ⟨en, h1, h2⟩ := except_bind_ok h
  unfold Sig.findExn at h1
  unfold Arity.sigEvWith
  split at h1
  · rename_i heq
    cases h1
    rw [heq]
    split at h2
    · cases h2; exact hk
    · cases h2
  · cases h1

theorem effOf_mk {n : String} {ts : List TT} : (T n true ts → EffOf T (.cau n ts)) ∧ (T n false ts → EffOf T (.sup n ts)) :=
  ⟨fun h _ _ hn => by cases hn; exact h, fun h _ _ hn => by cases hn; exact h⟩

/-- What `T` must hold of: the obligations of a let that occurs in the formula, and its events of the signature. -/
structure Makes (sg : Efc.Sig) (m : LetMap) (E : String → Prop) (A : String → Occ → Prop) (T : String → Bool → List TT → Prop) : Prop where
  fix : FixOf m T
  obl : ∀ p e ts, p = "Cau_" ∨ p = "Sup_" → (m.find e).isSome = true → E e → A e (.use ts.length) → T (p ++ e) true ts
  ev : ∀ c e ts et, m.find e = none → sigEnftype sg e = .ok et → (if c then Enftype.isCausable et else Enftype.isSuppressable et) = true →
    E e → A e (.use ts.length) → T e c ts

theorem mem_nexts {E : String → Prop} {A : String → Occ → Prop} : ∀ (g : TF), HasA E A g → ∀ x ∈ (destructNexts g).2, HasA E A x
  | .mk form info, h, x, hx => by
    cases form with
    | next i g =>
      rw [destructNexts] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact unA h
      · exact mem_nexts g (unA h) x hx
    | _ => simp [destructNexts] at hx

/-- **The effects of `replay`**: what holds of the obligations and events that the occurrences in the formula give holds of them all. -/
theorem replay_of {ctx : Ctx} {m : LetMap} {E : String → Prop} {A : String → Occ → Prop} (H : Makes ctx.sg m E A T) :
    ∀ (d : Deriv) (t : Enftype) (f : TF), HasA E A f → OptOf T (replay ctx m t f d) := by
  intro d
  induction d using (measure (sizeOf : Deriv → ℕ)).wf.induction with
  | h d ih =>
  intro t f hf
  rw [replay.eq_def]
  refine optOf_map ?_ fun cs h => ?_
  swap
  · have := clsOf_fix H.fix (c := .TT) (d := .leaf) h
    simpa [fixSols] using this
  have hp := ofFormA hf
  have last : ∀ g : TF, HasA E A g → HasA E A ((g :: (destructNexts g).2).getLast?.getD g) := fun g hg => by
    cases e : (g :: (destructNexts g).2).getLast? with
    | none => exact hg
    | some x =>
      rcases List.mem_cons.1 (List.mem_of_getLast? e) with rfl | h
      · exact hg
      · exact mem_nexts g hg x h
  have all : ∀ (t : Enftype) (fs : List TF) (ds : List Deriv), AllA E A fs → sizeOf ds < sizeOf d →
      OptOf T (((fs.zip ds).attach.mapM fun (x : {x // x ∈ fs.zip ds}) => replay ctx m t x.1.1 x.1.2).map List.flatten) := by
    intro t fs ds hfs hlt cs hcs cl hcl
    obtain ⟨css, h1, rfl⟩ := Option.map_eq_some_iff.1 hcs
    obtain ⟨c1, hc1, hcl⟩ := List.mem_flatten.1 hcl
    obtain ⟨x, -, h2⟩ := option_mapM_mem h1 c1 hc1
    exact ih _ (Nat.lt_trans (List.sizeOf_lt_of_mem (List.of_mem_zip x.2).2) hlt) _ _ (hfs _ (List.of_mem_zip x.2).1) _ h2 cl hcl
  split
  all_goals (first | exact optOf_none | skip)
  all_goals (rename_i heq; rw [heq] at hp)
  all_goals try dsimp only
  all_goals simp only [PartsA] at hp
  all_goals repeat' first
    | exact optOf_none
    | (refine all _ _ _ ?_ (by simp_wf); assumption)
    | exact optOf_some (clsOf_empty _ _)
    | exact optOf_quant _ _ _ (by assumption)
    | exact optOf_ev _ _ _ (by assumption)
    | exact optOf_next _ (by assumption)
    | exact clsOf_filter _ (by assumption)
    | exact clsOf_label _ (by assumption)
    | exact optOf_some (by assumption)
    | refine optOf_map ?_ fun _ _ => ?_
    | refine optOf_bind ?_ fun _ _ => ?_
    | refine ih _ (by simp_wf; try omega) _ _ ?_
    | split
  all_goals try first | assumption | exact hp.1 | exact hp.2 | exact (la_cons.1 hp).1 | exact hp _ (List.mem_of_getElem? (by assumption)) | exact hp _ (List.mem_of_getLast? (by assumption)) | exact sbA _ _ hp _ (by assumption)
  all_goals try first
    | (rename_i hm
       have h1 := H.obl "Cau_" _ _ (.inl rfl) (Option.isSome_iff_exists.2 ⟨_, hm⟩) hp.1 hp.2
       exact optOf_some (clsOf_one (effOf_mk.1 h1)))
    | (rename_i hm
       have h1 := H.obl "Sup_" _ _ (.inr rfl) (Option.isSome_iff_exists.2 ⟨_, hm⟩) hp.1 hp.2
       exact optOf_some (clsOf_one (effOf_mk.1 h1)))
    | (rename_i hm _ _ hs hb; exact optOf_some (clsOf_one (effOf_mk.1 (H.ev true _ _ _ hm hs (Bool.and_eq_true_iff.1 hb).2 hp.1 hp.2))))
    | (rename_i hm _ _ hs hb; exact optOf_some (clsOf_one (effOf_mk.2 (H.ev false _ _ _ hm hs (Bool.and_eq_true_iff.1 hb).2 hp.1 hp.2))))
    | exact last _ hp
    | exact mkA hp.2
    | exact mkA (la_cons.2 ⟨hp.1, la_cons.2 ⟨hp.2, la_nil⟩⟩)
  all_goals
    rename_i h1 h2
    refine optOf_some fun cl hcl => ?_
    rcases List.mem_append.1 hcl with hcl | hcl
    · exact ih _ (by simp_wf; omega) _ _ hp.1 _ h1 cl hcl
    · exact ih _ (by simp_wf; omega) _ _ hp.2 _ h2 cl hcl

theorem allowed_makes : Makes sg m (fun _ => True) (fun _ _ => True) (Allowed sg m) where
  fix := allowed_fix
  obl _ x _ hp _ _ _ := .inl ⟨rfl, internal_app hp x⟩
  ev c e ts et hm hs hk _ _ := .inr ⟨hm, sigEv_of hs (by cases c <;> exact hk)⟩

theorem hasA_true {f : TF} : HasA (fun _ => True) (fun _ _ => True) f := ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- **`replay` makes only allowed effects.** -/
theorem replay_ok (ctx : Ctx) (m : LetMap) (d : Deriv) (t : Enftype) (f : TF) : OptOf (Allowed ctx.sg m) (replay ctx m t f d) :=
  replay_of allowed_makes d t f hasA_true

/-- **A clause that `rebuildLet` makes** is one of `replay` for a part of the recipe, with the let's request before its guards and maybe another filter. -/
theorem rebuildLet_from {held : List LetD} {r : LetRecipe} {d : Deriv} {cs : List Clause} (h : rebuildLet sg held r d = some cs) :
    ∀ cl ∈ cs, ∃ p ∈ r.parts, ∃ d' cs0, replay { sg, b := p.b, allowTable := p.allowTable, held } p.m p.t p.body d' = some cs0 ∧
      ∃ c0 ∈ (fixSols p.m [(cs0, Constr.conj [], Deriv.leaf)]).flatMap (·.1), cl.effects = c0.effects ∧
        cl.trigger.guards = (guardLetClause r.name (r.args.map fun (v, _) => dummyVar v) p.t c0).trigger.guards := by
  let From (cl : Clause) : Prop := ∃ p ∈ r.parts, ∃ d' cs0, replay { sg, b := p.b, allowTable := p.allowTable, held } p.m p.t p.body d' = some cs0 ∧
      ∃ c0 ∈ (fixSols p.m [(cs0, Constr.conj [], Deriv.leaf)]).flatMap (·.1), cl.effects = c0.effects ∧
        cl.trigger.guards = (guardLetClause r.name (r.args.map fun (v, _) => dummyVar v) p.t c0).trigger.guards
  show ∀ cl ∈ cs, From cl
  have main : ∀ {ds : List Deriv} {css : List (List Clause)}, (r.parts.zip ds).mapM (fun ((p, d) : LetPart × Deriv) =>
      (replay { sg, b := p.b, allowTable := p.allowTable, held } p.m p.t p.body d).map fun cs =>
        ((fixSols p.m [(cs, Constr.conj [], Deriv.leaf)]).flatMap (·.1)).map
          (guardLetClause r.name (r.args.map fun (v, _) => dummyVar v) p.t)) = some css →
      ∀ cl ∈ css.flatten, From cl := by
    intro ds css h1 cl hcl
    obtain ⟨c1, hc1, hcl⟩ := List.mem_flatten.1 hcl
    obtain ⟨⟨p, d'⟩, hp, h2⟩ := option_mapM_mem h1 c1 hc1
    obtain ⟨c0, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
    exact ⟨p, (List.of_mem_zip hp).1, d', c0, h3, c, hc, rfl, rfl⟩
  have last : ∀ {css : List (List Clause)}, (∀ cl ∈ css.flatten, From cl) →
      (match r.extra with
        | some x => some ((withFilter (fun flt => andN [flt, x]) [(css.flatten, Constr.conj [], Deriv.leaf)]).flatMap (·.1))
        | none => some css.flatten) = some cs → ∀ cl ∈ cs, From cl := by
    intro css hcss h
    split at h
    · cases h
      intro cl hcl
      simp only [withFilter, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_map] at hcl
      obtain ⟨c, hc, rfl⟩ := hcl
      exact hcss c hc
    · cases h; exact hcss
  unfold rebuildLet at h
  dsimp only at h
  split at h
  · obtain ⟨ds, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨css, h1, h⟩ := Option.bind_eq_some_iff.1 h
    exact last (main h1) h
  · split at h
    · obtain ⟨ds, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨css, h1, h⟩ := Option.bind_eq_some_iff.1 h
      exact last (main h1) h
    · cases h
  · cases h

/-- The effects of the clauses that `rebuildLet` makes, for each part of the recipe. -/
theorem rebuildLet_of {S : LetPart → String → Bool → List TT → Prop} {held : List LetD} {r : LetRecipe} {d : Deriv} {cs : List Clause}
    (hS : ∀ p ∈ r.parts, FixOf p.m (S p) ∧ ∀ d, OptOf (S p) (replay { sg, b := p.b, allowTable := p.allowTable, held } p.m p.t p.body d))
    (h : rebuildLet sg held r d = some cs) : ∀ cl ∈ cs, ∀ e ∈ cl.effects, ∃ p ∈ r.parts, EffOf (S p) e := by
  intro cl hcl e he
  obtain ⟨p, hp, d', cs0, h3, c, hc, e1, -⟩ := rebuildLet_from h cl hcl
  exact ⟨p, hp, clsOf_fix (hS p hp).1 ((hS p hp).2 d' cs0 h3) c hc e (e1 ▸ he)⟩

/-- The clauses that `rebuildLet` makes have only allowed effects, for the maps of the recipe. -/
theorem rebuildLet_ok {held : List LetD} {r : LetRecipe} {d : Deriv} {cs : List Clause}
    (h : rebuildLet sg held r d = some cs) : ∀ cl ∈ cs, ∀ e ∈ cl.effects, ∃ m, EffOk sg m e := fun cl hcl e he =>
  let ⟨p, _, hp⟩ := rebuildLet_of (S := fun p => Allowed sg p.m) (fun p _ => ⟨allowed_fix, fun d => replay_ok _ p.m d p.t p.body⟩) h cl hcl e he
  ⟨p.m, hp⟩

/-- An event that a rule of the program may have with the action `c`. -/
def HeadOk (sg : Efc.Sig) (r : EF.RuleDef) : Prop :=
  ∃ n, r.event = EF.san n ∧ (r.action = .cause ∧ Arity.isInternal n = true ∨
    Arity.sigEvWith sg n (if r.action == .cause then Enftype.isCausable else Enftype.isSuppressable) = true)

theorem effectRule_head {labelOf : String → Option String} {trig : EF.EClause} {e : Effect} {r : EF.RuleDef}
    (h : EF.effectRule labelOf trig e = some r) (he : ∃ m, EffOk sg m e) : HeadOk sg r := by
  obtain ⟨m, he⟩ := he
  unfold EF.effectRule at h
  cases e <;> simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
    Option.bind_none, reduceCtorEq] at h <;>
    (subst h
     refine ⟨_, rfl, ?_⟩
     rcases he _ _ rfl with ⟨h1, h2⟩ | ⟨-, h2⟩
     · first | exact .inl ⟨rfl, h2⟩ | cases h1
     · exact .inr h2)

theorem compressed_rules {p q : EF.Program} (h : Compressed p q) :
    ∀ r' ∈ q.rules, ∃ r ∈ p.rules, r'.event = r.event ∧ r'.action = r.action := by
  induction h with
  | refl p => exact fun r hr => ⟨r, hr, rfl, rfl⟩
  | step a _ _ hm _ ih =>
    intro r' hr'
    obtain ⟨r1, hr1, h1, h2⟩ := ih r' hr'
    obtain ⟨r, hr, h3, h4⟩ := mapped_rules hm r1 hr1
    exact ⟨r, hr, h1.trans h3, h2.trans h4⟩
where
  mapped_rules {p q : EF.Program} {f : EF.EClause → Except String EF.EClause} {drop : String}
      (h : EF.mapClauses p f drop = .ok q) : ∀ r' ∈ q.rules, ∃ r ∈ p.rules, r'.event = r.event ∧ r'.action = r.action := by
    intro r' hr'
    have h2 := mapClauses_rules h
    clear h
    generalize p.rules = l1 at h2 ⊢
    generalize q.rules = l2 at h2 hr'
    induction h2 with
    | nil => cases hr'
    | cons h1 _ ih =>
      rcases List.mem_cons.1 hr' with rfl | hr'
      · obtain ⟨t, -, rfl⟩ := h1; exact ⟨_, .head _, rfl, rfl⟩
      · obtain ⟨r, hr, h⟩ := ih hr'; exact ⟨r, .tail _ hr, h⟩

theorem reorder_rules (q : EF.Program) :
    ∀ r' ∈ (EF.reorderProgram q).rules, ∃ r ∈ q.rules, r'.event = r.event ∧ r'.action = r.action := by
  unfold EF.reorderProgram
  split
  · rename_i h; exact compressed_rules.mapped_rules h
  · exact fun r hr => ⟨r, hr, rfl, rfl⟩

theorem guard_head (known : List String) (r : EF.RuleDef) :
    (EF.guardObligation known r).event = r.event ∧ (EF.guardObligation known r).action = r.action := by
  unfold EF.guardObligation
  simp only []
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- The rules of a compiled program come from the effects of the clauses. -/
theorem compile_heads {py : Option String} {tnf : TNFormula} {pg : EF.Program} (h : EF.compile sg py tnf = .ok pg)
    (hc : ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∃ m, EffOk sg m e) : ∀ r ∈ pg.rules, HeadOk sg r := by
  simp only [EF.compile] at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨lets, -, h⟩ := bind_ok' h
  obtain ⟨items, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨perClause, hpc, h⟩ := bind_ok' h
  obtain ⟨q, hq, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro r hr
  obtain ⟨r1, hr1, e1, a1⟩ := reorder_rules q r hr
  obtain ⟨r2, hr2, e2, a2⟩ := compressed_rules (compress_chain hq) r1 hr1
  obtain ⟨r3, hr3, rfl⟩ := List.mem_map.1 hr2
  obtain ⟨rs, hrs, hr3⟩ := List.mem_flatten.1 hr3
  obtain ⟨cl, hcl, h1⟩ := except_mapM_mem hpc hrs
  obtain ⟨trig, labelOf, -, rfl⟩ := clauseRules_mem h1
  obtain ⟨e, he, h2⟩ := List.mem_filterMap.1 hr3
  obtain ⟨n, h3, h4⟩ := effectRule_head h2 (hc cl hcl e he)
  obtain ⟨g1, g2⟩ := guard_head _ r3
  have ha : r.action = r3.action := by rw [a1, a2, g2]
  exact ⟨n, by rw [e1, e2, g1, h3], by rw [ha]; exact h4⟩

/-- **What the revalidated clauses cause or suppress.** -/
theorem revalidated_ok {py : Option String} {lf : LFormula TVar} {tnf t' : TNFormula} {pg : EF.Program}
    (hcf : EF.compileFront sg py lf tnf = .ok pg) (hv : EF.revalidate sg tnf true = .ok t') :
    EF.compile sg py t' = .ok pg ∧ ∀ cl ∈ t'.clauses, ∀ e ∈ cl.effects, ∃ m, EffOk sg m e := by
  obtain ⟨-, -, -, hcc⟩ := Front.compileFront_spec hcf
  obtain ⟨tnf2, hv2, hcomp, -, -, -, -, -, -, -, ⟨b, at', held, m, f, d, -, hrep⟩, -, -, -, -, -, -, -, -, -, lcs, hlcs, hdrop⟩ :=
    checked_main hcc
  rw [hv] at hv2; cases hv2
  refine ⟨hcomp, fun cl hcl e he => ?_⟩
  rw [← List.take_append_drop t'.mainCount t'.clauses, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · exact ⟨m, replay_ok _ m d .cau f _ hrep cl hcl e he⟩
  · rw [hdrop] at hcl
    obtain ⟨r, d, cs, -, h1, h2⟩ := checked_let hlcs hcl
    exact rebuildLet_ok h1 cl h2 e he

/-- The enforceable events of the signature are events of the log, none of them `tick` or `~tp`. -/
def Enforceable (sg : Efc.Sig) : Prop := ∀ n p, sg.find? n = some (.pred p) →
  (p.enftype.isCausable = true ∨ p.enftype.isSuppressable = true) → p.kind = .Trace ∧ n ≠ "tick" ∧ n ≠ "~tp"

theorem sigEv_out {n : String} {ok : Enftype → Bool} (h : Arity.sigEvWith sg n ok = true) :
    ∃ p, sg.find? n = some (.pred p) ∧ ok p.enftype = true := by
  unfold Arity.sigEvWith at h
  split at h
  · exact ⟨_, by assumption, h⟩
  · cases h

/-- **The effects are named by events of the signature or obligations**: the premise of `tp_names`. -/
theorem effectsNamed {py : Option String} {lf : LFormula TVar} {tnf t' : TNFormula} {pg : EF.Program} (hs : Enforceable sg)
    (hcf : EF.compileFront sg py lf tnf = .ok pg) (hv : EF.revalidate sg tnf true = .ok t') : EffectsNamed sg t' := by
  intro cl hcl e he n hn
  obtain ⟨m, hm⟩ := (revalidated_ok hcf hv).2 cl hcl e he
  have hn' : ∃ c, EF.effTarget e = some (n, c) := by
    cases e <;> simp only [effName, Option.some.injEq, reduceCtorEq] at hn <;> (subst hn; exact ⟨_, rfl⟩)
  obtain ⟨c, hc⟩ := hn'
  rcases hm n c hc with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inr (by rw [← reserved_starts]; exact h)
  · obtain ⟨p, hp, hk⟩ := sigEv_out h
    obtain ⟨h1, h2, h3⟩ := hs n p hp (by cases c <;> simp_all)
    obtain ⟨d, hd, h4⟩ := List.mem_map.1 (Gen.mem_declared.2 ⟨p, hp, h1, rfl, h3, h2⟩)
    exact .inl ⟨d, hd, congrArg Prod.fst h4⟩

theorem kindT {k : Efc.PredKind} : (k == .Trace) = true ↔ k = .Trace := by
  cases k <;> simp only [reduceCtorEq, iff_false, iff_true] <;> first | rfl | exact fun h => Bool.noConfusion h

/-- The test `sigOk` of `front` gives it. -/
theorem enforceable_of (h : Efc.Pol.sigOk sg = true) : Enforceable sg := by
  intro n p hp hc
  obtain ⟨⟨k, e⟩, hk, he⟩ := Option.map_eq_some_iff.1 hp
  have hn : k = n := by simpa using List.find?_some hk
  dsimp only at he
  subst hn he
  have h1 := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 _ (List.mem_of_find?_eq_some hk)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, kindT, bne_iff_ne,
    and_assoc] at h1
  refine h1.2.resolve_left fun h2 => ?_
  rcases hc with hc | hc
  · rw [h2.1] at hc; cases hc
  · rw [h2.2] at hc; cases hc

/-- **Check 18**, of every program that is built. -/
theorem effectsOk_build {fixSince : Bool} {f0 : TyFormula} {py : Option String} {tnf : TNFormula} {o : Fragment.Out}
    (h : Fragment.build fixSince sg f0 py tnf = .ok o) : Arity.effectsOk sg o.l = true := by
  have hsan : ∀ n, EF.san n = n := fun _ => rfl
  unfold Fragment.build at h
  obtain ⟨lf, -, h⟩ := bind_ok' h
  obtain ⟨pg, hcf, h⟩ := bind_ok' h
  obtain ⟨tnf2, hv, h⟩ := bind_ok' h
  obtain ⟨⟨l, sf⟩, hgo, h⟩ := bind_ok' h
  obtain ⟨l', hl, h⟩ := bind_ok' h
  cases h
  obtain ⟨hcomp, hcl⟩ := revalidated_ok hcf hv
  have hh := compile_heads hcomp hcl
  obtain ⟨s0, sf', -, -, hok, -, -, -, -, -, -, hsecs, -, -, -, hgo'⟩ := LoadProof.load_full hl
  rw [hgo] at hgo'
  cases hgo'
  unfold Arity.effectsOk Check.rules
  refine List.all_eq_true.2 fun r hr => ?_
  obtain ⟨sec, hsec, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨rd, hrd, hof⟩ : ∃ rd ∈ pg.rules, LoadProof.RuleOf s0 sf l.prog.excuses rd r := by
    clear hgo hl
    unfold LoadProof.SecsOf at hsecs
    obtain ⟨sd, -, -, h2⟩ := f2_right hsecs sec hsec
    obtain ⟨i, -, rd, h3, h4, -⟩ := f2_right h2 r hr
    exact ⟨rd, List.mem_of_getElem? (by simpa using h3), h4⟩
  obtain ⟨n, h1, h2⟩ := hh rd hrd
  obtain ⟨-, ⟨h3, -⟩, h4, -⟩ := hof
  have h5 : l.names = sf.names.toList := (Gen.Ef.EfProof.loadGo_out hgo).1
  rw [h5, Array.getElem?_toList, hok.numName _ _ h3, h1, hsan]
  dsimp only
  rw [h4]
  cases ha : rd.action with
  | cause =>
    rw [ha] at h2
    rw [if_pos (by rfl), Bool.or_comm, Bool.or_eq_true]
    exact h2.imp (·.2) id
  | suppress =>
    rw [ha] at h2
    rw [if_neg (by decide)]
    exact h2.resolve_left (fun h => by cases h.1)
where
  f2_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
    | _, _, .nil, _, h => by cases h
    | _, _, .cons hab hs, b, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨a, ha, h⟩ := f2_right hs b h
        exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

#print axioms effectsOk_build
#print axioms effectsNamed
#print axioms enforceable_of

end EnfflashVerified.Checks
