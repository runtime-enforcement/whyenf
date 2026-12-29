/- **`HeldFine`**: `heldOf` works on what the policy defers, and `heldOk` accepts what it makes; also over the lets that come later. -/
import Proof.New.Typing.AllExact
import Proof.New.Typing.Canon
import Proof.New.Typing.CoreKeep
import Proof.Compiler.HeldSem
set_option linter.unusedVariables false
open Efc Efc.Enf
open EnfflashVerified.EnfNames (NF NL NT Parts nf_mk parts nl_cons nl_iff nt_pull nt_make)

namespace HeldAll
open AuxAll

/-! ## `heldSpec` reads the lets `m` only at the names of the formula -/

def Same (m m' : LetMap) (r : String) : Prop := guardQuality m r = guardQuality m' r

variable {m m' : LetMap}

mutual
theorem aux_congr (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) :
    ∀ (p : Bool) (f : TF), NF (Same m m') f → pullGuardAux m x al tr base p f = pullGuardAux m' x al tr base p f
  | p, .mk form i, h => by
    have h' := parts.1 (nf_mk.1 h)
    cases form with
    | TT | FF | eqConst => cases p <;> simp only [pullGuardAux]
    | pred r ts =>
      have h' : guardQuality m r = guardQuality m' r := h'
      cases p <;> simp only [pullGuardAux, h']
    | neg f | label _ f | agg _ _ _ _ f | top _ _ _ _ f | «exists» _ f | «forall» _ f =>
      simp only [pullGuardAux, aux_congr x al tr base _ f h']
    | and s fs | or s fs =>
      cases p <;> simp only [pullGuardAux, find_congr x al tr base _ fs h', all_congr x al tr base _ fs h']
    | imp s f g => cases p <;> simp only [pullGuardAux, aux_congr x al tr base _ f h'.1, aux_congr x al tr base _ g h'.2]
    | _ => simp only [pullGuardAux]
theorem find_congr (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) :
    ∀ (p : Bool) (fs : List TF), NL (Same m m') fs → ∀ i, pullGuardFind m x al tr base p fs i = pullGuardFind m' x al tr base p fs i
  | p, [], _, i => by simp only [pullGuardFind]
  | p, f :: fs, h, i => by
    rw [nl_cons] at h
    simp only [pullGuardFind, aux_congr x al tr base p f h.1, find_congr x al tr base p fs h.2]
theorem all_congr (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) :
    ∀ (p : Bool) (fs : List TF), NL (Same m m') fs → pullGuardAll m x al tr base p fs = pullGuardAll m' x al tr base p fs
  | p, [], _ => by simp only [pullGuardAll]
  | p, f :: fs, h => by
    rw [nl_cons] at h
    simp only [pullGuardAll, aux_congr x al tr base p f h.1, all_congr x al tr base p fs h.2]
end

theorem try_congr {x p t al} (h : NT (Same m m') t) : tryPullingGuard m x p t al = tryPullingGuard m' x p t al := by
  unfold tryPullingGuard
  dsimp only
  rw [aux_congr x al t _ p _ h.1]
  refine congrArg (fun b => if (!t.guards.isEmpty && b) = true then some t else
    pullGuardAux m' x al t (if t.guards.isEmpty = true then [[]] else t.guards) p t.filter) ?_
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.all_eq_true, List.any_eq_true]
  refine forall_congr' fun fs => forall_congr' fun hfs => exists_congr fun g => and_congr_right fun hg => ?_
  have h1 := h.2 fs hfs g hg
  obtain ⟨gf, gi⟩ := g
  cases gf with
  | pred r trms =>
    have h2 : guardQuality m r = guardQuality m' r := parts.1 (nf_mk.1 h1)
    simp only [F.form, h2]
  | _ => exact Iff.rfl

theorem pull_congr {ctx : Ctx} {x p t} (h : NT (Same m m') t) : pullGuard ctx m x p t = pullGuard ctx m' x p t := by
  unfold pullGuard; simp only [try_congr h]

theorem fold_congr {ctx : Ctx} {p} : ∀ (vars : List TVar) {t : Trigger}, NT (Same m m') t →
    vars.foldr (quantStep ctx m p) (some t) = vars.foldr (quantStep ctx m' p) (some t) ∧
    ∀ t', vars.foldr (quantStep ctx m p) (some t) = some t' → NT (Same m m') t'
  | [], t, h => ⟨rfl, fun t' e => by cases e; exact h⟩
  | x :: vars, t, h => by
    obtain ⟨h1, h2⟩ := fold_congr (ctx := ctx) (p := p) vars h
    simp only [List.foldr_cons]
    rw [← h1]
    cases hr : vars.foldr (quantStep ctx m p) (some t) with
    | none => exact ⟨rfl, fun t' e => by cases e⟩
    | some u =>
      have hu := h2 u hr
      simp only [quantStep, Option.bind_some, pull_congr (ctx := ctx) hu, true_and]
      intro t' e
      split at e
      · cases e
      · exact nt_pull hu e

theorem make_congr {ctx : Ctx} {w a ps f args} (h : NF (Same m m') f) : heldSpecMake ctx m w a ps f args = heldSpecMake ctx m' w a ps f args := by
  unfold heldSpecMake; simp only [(fold_congr (ctx := ctx) (p := true) ps (nt_make h)).1]

theorem spec_congr {ctx : Ctx} {i f} (h : NF (Same m m') f) : heldSpec ctx m i f = heldSpec ctx m' i f := by
  obtain ⟨g, u⟩ := f
  unfold heldSpec
  simp only [make_congr h]
  cases i with
  | U _ => rfl
  | B _ _ =>
    simp only [F.form]
    cases g with
    | pred r ts =>
      have h' : guardQuality m r = guardQuality m' r := parts.1 (nf_mk.1 h)
      have h2 : ∀ {w a ps us args}, heldSpecMake ctx m w a ps (mkF (.pred r us)) args = heldSpecMake ctx m' w a ps (mkF (.pred r us)) args :=
        fun {w a ps us args} => make_congr (nf_mk.2 (parts.2 (show Parts (Same m m') (.pred r us) from h')))
      simp only [h2]
    | _ => rfl

/-! ## `heldSpec` never fails, and is fixed by the body it makes -/

theorem fold_core {ctx : Ctx} {p} : ∀ (vars : List TVar) {t t' : Trigger}, CoreKeep.CoreT t →
    vars.foldr (quantStep ctx m p) (some t) = some t' → CoreKeep.CoreT t'
  | [], t, t', h, e => by cases e; exact h
  | x :: vars, t, t', h, e => by
    simp only [List.foldr_cons] at e
    cases hr : vars.foldr (quantStep ctx m p) (some t) with
    | none => rw [hr] at e; cases e
    | some u =>
      rw [hr] at e
      simp only [quantStep, Option.bind_some] at e
      split at e
      · cases e
      · exact CoreKeep.nt_pull (fold_core vars h hr) e

theorem make_form {ctx : Ctx} {w a ps f args} : heldSpecMake ctx m w a ps f args =
    if hasQuant f = true then .ok none else match ps.foldr (quantStep ctx m true) (some (Trigger.make f)) with
      | none => .ok none
      | some t => match pastUnder true t.filter with
        | .error e => .error e
        | .ok g => .ok (some { params := ps, window := w, inner := f, body := mkF (.once w f), trigger := { t with filter := g }, args, marker := a == 0 }) := by
  unfold heldSpecMake
  cases hasQuant f
  · simp only [Bool.false_eq_true, if_false]
    cases ps.foldr (quantStep ctx m true) (some (Trigger.make f)) with
    | none => rfl
    | some t => cases h : pastUnder true t.filter <;> simp only [h] <;> rfl
  · rfl

theorem make_ok {ctx : Ctx} {w a ps f args} (h : CoreKeep.Core f) : ∃ o, heldSpecMake ctx m w a ps f args = .ok o := by
  rw [make_form]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · rename_i t ht
    obtain ⟨g, hg⟩ := CoreKeep.under true t.filter (fold_core ps (CoreKeep.gt_make h) ht).1
    rw [hg]; exact ⟨_, rfl⟩

/-- What `heldSpecMake` makes. -/
theorem make_eq {ctx : Ctx} {w a ps f args hs} (h : heldSpecMake ctx m w a ps f args = .ok (some hs)) :
    hs.params = ps ∧ hs.window = w ∧ hs.body = mkF (.once w f) := by
  rw [make_form] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- The trigger is the same for other arguments. -/
theorem make_same {ctx : Ctx} {w w' a a' ps f args args2 hs hs'} (h : heldSpecMake ctx m w a ps f args = .ok (some hs))
    (h' : heldSpecMake ctx m w' a' ps f args2 = .ok (some hs')) : hs.trigger = hs'.trigger := by
  rw [make_form] at h h'
  split at h
  · cases h
  rename_i hq
  rw [if_neg hq] at h'
  split at h
  · cases h
  rename_i t ht
  simp only [ht] at h'
  split at h
  · cases h
  rename_i g hg
  simp only [hg] at h'
  cases h; cases h'; rfl

/-! ## The parameters are fixed by the body -/

/-- The formulas that may be held: no LET, aggregation or type annotation inside; floats that keep their bits; names that are not the
    compiler's (`Cau_...`) and satisfy `P`; no variable `_h0`, which is the compiler's name for a column of a held event. -/
structure Good (P : String → Prop) (f : TF) : Prop where
  core : CoreKeep.Core f
  canon : Canon.form f
  names : NF P f
  reserved : ∀ n ∈ fNames f, EF.reservedName n = false
  vars : ∀ x ∈ fv f, x.1 ≠ "_h0"

theorem Good.mono {P P' : String → Prop} {f} (h : Good P f) (hp : ∀ n, P n → P' n) : Good P' f :=
  ⟨h.core, h.canon, fun n hn => hp n (h.names n hn), h.reserved, h.vars⟩

/-- The two ways to hold `f`: with its variables as columns, or with columns `_h0`, `_h1`, ... for the arguments of an event. -/
inductive Way (f : TF) : List TVar → TF → Prop
  | own : Way f (fv f) f
  | cols {r trms ps} : f.form = .pred r trms → (ps = [] ∨ ∃ ty l, ps = ("_h0", ty) :: l) → Way f ps (mkF (.pred r (ps.map dummyVar)))

theorem optAll_cons {α : Type} : ∀ {l : List (Option α)} {o : Option α} {ps}, optAll (o :: l) = some ps → ∃ x l', o = some x ∧ ps = x :: l' := by
  intro l o ps h
  cases o with
  | none => simp [optAll] at h
  | some x =>
    rw [optAll, List.mapM_cons] at h
    simp only [id, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨l', -, rfl⟩ := h
    exact ⟨x, l', rfl, rfl⟩

theorem spec_way {ctx : Ctx} {i f hs} (h : heldSpec ctx m i f = .ok (some hs)) :
    ∃ w a ps inner args, heldSpecMake ctx m w a ps inner args = .ok (some hs) ∧ Way f ps inner := by
  unfold heldSpec at h
  cases i with
  | U a0 => cases h
  | B a0 bnd =>
    simp only [Enf.Interval.left] at h
    by_cases hge : bnd.minSeconds ≥ a0.minSeconds
    swap
    · rw [if_neg hge] at h; cases h
    rw [if_pos hge] at h
    generalize hmk : heldSpecMake ctx m _ _ (fv f) f _ = r at h
    cases r with
    | error e => cases h
    | ok o =>
      cases o with
      | some hs1 =>
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h; exact ⟨_, _, _, _, _, hmk, .own⟩
      | none =>
        simp only [bind, Except.bind] at h
        split at h
        · rename_i r trms hform
          split at h
          · rename_i pd hpd
            split at h
            · rename_i params hparams
              split at h
              · refine ⟨_, _, _, _, _, h, .cols hform ?_⟩
                cases hz : pd.argTtts with
                | nil => rw [hz] at hparams; simp [optAll] at hparams; exact .inl hparams
                | cons a l =>
                  rw [hz] at hparams
                  simp only [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons, List.map_cons] at hparams
                  obtain ⟨x, l', h1, h2⟩ := optAll_cons hparams
                  obtain ⟨_, ttt⟩ := a
                  cases ttt <;> simp at h1
                  exact .inr ⟨_, l', by rw [h2, ← h1]; rfl⟩
              · cases h
            · cases h
          · cases h
        · cases h

theorem spec_ok {ctx : Ctx} {i f} (hf : CoreKeep.Core f) : ∃ o, heldSpec ctx m i f = .ok o := by
  unfold heldSpec
  cases i with
  | U a0 => exact ⟨_, rfl⟩
  | B a0 bnd =>
    simp only [Enf.Interval.left]
    split
    swap
    · exact ⟨_, rfl⟩
    obtain ⟨o, ho⟩ := make_ok (ctx := ctx) (m := m) (w := .B (.second 0) (.second (bnd.minSeconds - a0.minSeconds))) (a := a0.minSeconds)
      (ps := fv f) (args := (fv f).map dummyVar) hf
    rw [ho]
    cases o with
    | some hs => exact ⟨_, rfl⟩
    | none =>
      simp only [bind, Except.bind]
      repeat' split
      all_goals first | exact ⟨_, rfl⟩ | exact make_ok (CoreKeep.gf_mk.2 (by simp [CoreKeep.CoreF]))

theorem dummy_inj : ∀ {a b : List TVar}, a.map dummyVar = b.map dummyVar → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq, dummyVar, Efc.Term.var.injEq] at h
    rw [h.1, dummy_inj h.2]

theorem way_one {P P' f g ps ps' inner} (h : Way f ps inner) (h' : Way g ps' inner) (hf : Good P f) (hg : Good P' g) : ps = ps' := by
  have key : ∀ {P r} {ps : List TVar} {f : TF}, f = mkF (.pred r (ps.map dummyVar)) → Good P f →
      (ps = [] ∨ ∃ ty l, ps = ("_h0", ty) :: l) → fv f = ps := by
    intro P r ps f e hf h
    subst e
    rcases h with rfl | ⟨ty, l, rfl⟩
    · simp [mkF, fv, fvForm, Efc.Term.fvList, setOfList]
    · obtain ⟨z, hz, e⟩ := EnfflashVerified.mem_setOfList (xs := ("_h0", ty) :: l) (.head _)
      refine absurd e (hf.vars z ?_)
      change _ ∈ setOfList (Efc.Term.fvList _)
      rw [EnfflashVerified.fvList_dummy]
      exact hz
  cases h with
  | own => cases h' with
    | own => rfl
    | cols h1 h2 => exact key rfl hf h2
  | cols h1 h2 =>
    generalize he : mkF (.pred _ _) = inner at h'
    cases h' with
    | own => exact (key he.symm hg h2).symm
    | cols h3 h4 =>
      simp only [mkF, F.mk.injEq, Form.pred.injEq] at he
      exact dummy_inj he.1.2

theorem way_canon {P f ps inner} (h : Way f ps inner) (hf : Good P f) : Canon.form inner := by
  cases h with
  | own => exact hf.canon
  | cols _ _ =>
    simp only [mkF, Canon.form, Canon.frm]
    generalize ps = l
    induction l with
    | nil => simp [Canon.terms]
    | cons x l ih => simp only [List.map_cons, Canon.terms, dummyVar, Canon.term, true_and]; exact ih

/-- Two held specs with equal bodies are the same table. -/
theorem spec_one {ctx : Ctx} {P P' i i' f g hs hs'} (h : heldSpec ctx m i f = .ok (some hs)) (h' : heldSpec ctx m i' g = .ok (some hs'))
    (hf : Good P f) (hg : Good P' g) (hb : (hs.body == hs'.body) = true) :
    hs.body = hs'.body ∧ hs.params = hs'.params ∧ hs.window = hs'.window ∧ hs.trigger = hs'.trigger := by
  obtain ⟨w, a, ps, inner, args, h1, w1⟩ := spec_way h
  obtain ⟨w', a', ps', inner', args2, h2, w2⟩ := spec_way h'
  obtain ⟨p1, q1, b1⟩ := make_eq h1
  obtain ⟨p2, q2, b2⟩ := make_eq h2
  have e : hs.body = hs'.body := by
    refine Canon.form_eq _ _ hb ?_ ?_
    · rw [b1]; simpa only [mkF, Canon.form, Canon.frm] using way_canon w1 hf
    · rw [b2]; simpa only [mkF, Canon.form, Canon.frm] using way_canon w2 hg
  have e' := e
  rw [b1, b2] at e'
  simp only [mkF, F.mk.injEq, Form.once.injEq, and_true] at e'
  obtain ⟨rfl, rfl⟩ := e'
  obtain rfl := way_one w1 w2 hf hg
  exact ⟨e, by rw [p1, p2], by rw [q1, q2], make_same h1 h2⟩

/-! ## The invariant -/

/-- The held let `ld` is the table of some formula of the policy. -/
def Fit (ctx : Ctx) (m : LetMap) (P : String → Prop) (ld : LetD) : Prop :=
  ∃ i f hs, heldSpec ctx m i f = .ok (some hs) ∧ Good P f ∧ ld.body = hs.body ∧ ld.args.map (·.1) = hs.params ∧
    ld.switchPos = some (.once hs.window hs.trigger)

def Inv (ctx : Ctx) (m : LetMap) (P : String → Prop) (st : St) : Prop := ∀ ld ∈ st.held, Fit ctx m P ld

/-- The invariant stays when lets are added whose names are not in `P`. -/
theorem Inv.lets {ctx : Ctx} {P P' : String → Prop} {st} (h : Inv ctx m P st) (hm : ∀ r, P r → Same m m' r) (hp : ∀ r, P r → P' r) :
    Inv ctx m' P' st := by
  intro ld hl
  obtain ⟨i, f, hs, h1, h2, h3⟩ := h ld hl
  exact ⟨i, f, hs, by rw [← spec_congr fun n hn => hm n (h2.names n hn)]; exact h1, h2.mono hp, h3⟩

theorem ok_of {ctx : Ctx} {P i f hs ld} {n : String} (h : heldSpec ctx m i f = .ok (some hs)) (hf : Good P f) (hn : ld.name = n)
    (hb : ld.body = hs.body) (ha : ld.args.map (·.1) = hs.params) (hw : ld.switchPos = some (.once hs.window hs.trigger)) {hl}
    (hm : ld ∈ hl) : heldOk ctx m hl i f (some ⟨n, hs.args, hs.marker⟩) = true := by
  simp only [heldOk, h, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  refine ⟨fun r hr => by simp [hf.reserved r hr], ld, hm, ⟨⟨by simp [hn], by rw [hb]; exact Canon.fbeq_refl _⟩, by rw [ha]; simp⟩, ?_⟩
  rw [hw]; simp

/-- The new held let. -/
def newLet (ctx : Ctx) (st : St) (hs : HeldSpec) : LetD :=
  let imp : Sols := .impossible (.formula none hs.inner Enftype.obs)
  LetD.mk s!"Held{EF.startAt ctx.sg.eventNames + st.held.length}" none (hs.params.map fun v => (v, (none : Option Ty)))
    hs.body hs.body imp imp (some (.once hs.window hs.trigger)) none none

theorem heldOf_some {ctx : Ctx} {i f hs st} (ho : heldSpec ctx m i f = .ok (some hs)) :
    heldOf ctx m i f st = match st.held.find? (·.body == hs.body) with
      | some h => .ok (some ⟨h.name, hs.args, hs.marker⟩, st)
      | none => .ok (some ⟨(newLet ctx st hs).name, hs.args, hs.marker⟩, { st with held := st.held ++ [newLet ctx st hs] }) := by
  unfold heldOf
  rw [ho]
  change (match st.held.find? (fun x : LetD => x.body == hs.body) with
    | some h => (do let y ← pure h.name; pure (some ⟨y, hs.args, hs.marker⟩) : EM (Option Held))
    | none => (do set { st with held := st.held ++ [newLet ctx st hs] }; let y ← pure (newLet ctx st hs).name; pure (some ⟨y, hs.args, hs.marker⟩))) st = _
  cases st.held.find? (·.body == hs.body) <;> rfl

variable [AuxRules.CC]

/-- **`heldOf` works for the formulas of a policy, and `heldOk` accepts what it makes.** -/
theorem fine {ctx : Ctx} {P : String → Prop} : HeldFine ctx m (Inv ctx m P) fun _ f => Good P f where
  made {i f st} hf hI := by
    obtain ⟨o, ho⟩ := spec_ok (ctx := ctx) (m := m) (i := i) hf.core
    cases o with
    | none =>
      refine ⟨none, st, ?_, hI, .refl _, fun _ _ => rfl⟩
      unfold heldOf; rw [ho]; rfl
    | some hs =>
      cases hfi : st.held.find? (·.body == hs.body) with
      | some h0 =>
        have hm := List.mem_of_find?_eq_some hfi
        have hb := List.find?_some hfi
        obtain ⟨i', g, hs', h1, h2, h3, h4, h5⟩ := hI h0 hm
        have hb : (h0.body == hs.body) = true := hb
        rw [h3] at hb
        obtain ⟨e1, e2, e3, e4⟩ := spec_one h1 ho h2 hf hb
        refine ⟨some ⟨h0.name, hs.args, hs.marker⟩, st, ?_, hI, .refl _, fun hl hs' => ?_⟩
        · rw [heldOf_some ho, hfi]
        · exact ok_of ho hf rfl (h3.trans e1) (h4.trans e2) (by rw [h5, e3, e4]) (hs' hm)
      | none =>
        let ld := newLet ctx st hs
        have ha : ld.args.map (·.1) = hs.params := by simp [ld, newLet, Function.comp_def]
        refine ⟨some ⟨ld.name, hs.args, hs.marker⟩, { st with held := st.held ++ [ld] }, ?_, ?_, ⟨[ld], rfl⟩, fun hl hs' => ?_⟩
        · rw [heldOf_some ho, hfi]
        · intro l hl
          rcases List.mem_append.1 hl with hl | hl
          · exact hI l hl
          · rw [List.mem_singleton.1 hl]; exact ⟨i, f, hs, ho, hf, rfl, ha, rfl⟩
        · exact ok_of ho hf rfl rfl ha rfl (hs' (List.mem_append_right _ (.head _)))

end HeldAll
