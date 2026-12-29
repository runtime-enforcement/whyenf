/-
  **What `TyD` types, `aux` has a derivation for** (`by_ofD`): its clauses are as `TyD` says (`InvC`), and are those of `Δ` (`Mat`).
-/
import Proof.New.Typing.Mat
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf AuxAll AuxRules AtomsOf
namespace GuardKeep
variable [AuxRules.CC]

def HasD (ctx : Ctx) (m : LetMap) (G : String → Prop) (b : Bool) (u : Kind) (f : TF) (D W : Nat → TVar → Prop) (Δ : List DC) : Prop :=
  ∃ d, By ctx m b f d ∧ Clauses ctx m b f d fun cs => InvC m G u D W cs ∧ Mat m Δ cs

local macro "backC" ht:term " at " h:ident : tactic => `(tactic| (unfold replay at $h:ident; simp only [($ht).cau.1, ($ht).cau.2, F.form] at $h:ident))
local macro "backS" ht:term " at " h:ident : tactic => `(tactic| (unfold replay at $h:ident; simp only [($ht).sup.1, ($ht).sup.2, F.form] at $h:ident))

variable {ctx : Ctx} {m : LetMap} {K : Caps}

theorem mat_one {c : TF} {ef : Eff} {tr : Trigger} {e : Effect} {ls} (h : EM m e ef) (ht : TA (AC m c) tr) : Mat m [⟨c, ef⟩] [{ trigger := tr, effects := [e], labels := ls }] := by
  intro cl hc e' he
  rw [List.mem_singleton.1 hc] at he ⊢
  rw [List.mem_singleton.1 he]
  exact ⟨_, .head _, h, ht⟩

theorem mem_without {fs : List TF} {k : Nat} {g : TF} (h : g ∈ (fs.take k).reverse ++ fs.drop (k + 1)) : g ∈ without fs k := by
  unfold without
  rw [List.eraseIdx_eq_take_drop_succ]
  simpa using h

theorem has_listD {G b} {u : Kind} {D W} {Δ : TF → List DC} : ∀ {fs : List TF}, (∀ f ∈ fs, HasD ctx m G b u f D W (Δ f)) →
    ∃ ds, List.Forall₂ (By ctx m b) fs ds ∧ List.Forall₂ (fun f d => Clauses ctx m b f d fun cs => InvC m G u D W cs ∧ Mat m (Δ f) cs) fs ds
  | [], _ => ⟨[], .nil, .nil⟩
  | f :: fs, h => by
    obtain ⟨d, h1, h2⟩ := h f (.head _)
    obtain ⟨ds, h3, h4⟩ := has_listD fun g hg => h g (.tail _ hg)
    exact ⟨d :: ds, .cons h1 h3, .cons h2 h4⟩

theorem mat_list {b t hl} {Δ : TF → List DC} {fs : List TF} {ds' : List Deriv} {cs} (ht : Pol b t)
    (h : List.Forall₂ (fun f d => Clauses ctx m b f d (Mat m (Δ f))) fs (erL ds'))
    (hr : ((fs.zip ds').attach.mapM fun (x : {x // x ∈ fs.zip ds'}) => replay (At ctx hl) m t x.1.1 x.1.2) = some cs) : Mat m (fs.flatMap Δ) cs.flatten := by
  rw [mapM_attach' (fs.zip ds') fun x => replay (At ctx hl) m t x.1 x.2] at hr
  have key : ∀ x ∈ fs.zip ds', Clauses ctx m b x.1 (er x.2) (Mat m (Δ x.1)) := by
    clear hr
    induction fs generalizing ds' with
    | nil => intro x hx; simp at hx
    | cons f fs ih =>
      cases ds' with
      | nil => intro x hx; simp at hx
      | cons d ds =>
        rw [erL] at h
        cases h with
        | cons h1 h2 =>
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact h1
          · exact ih h2 x hx
  intro cl hc
  obtain ⟨c, h1, h2⟩ := List.mem_flatten.1 hc
  obtain ⟨x, hx, e⟩ := optM_mem hr c h1
  exact (key x hx t ht hl c x.2 rfl e).sub (fun d hd => List.mem_flatMap.2 ⟨x.1, (List.of_mem_zip hx).1, hd⟩) cl h2

/-- **C10 with the clauses**: the clauses are as `TyD` says, and are those of `Δ`. -/
theorem by_ofD (h21 : quantStep ctx m true = quantStepC ctx m true) (hK : Names ctx m K) {b} {u : Kind} {f D W Δ} (h : TyD K b u f D W Δ) :
    HasD ctx m K.G b u f D W Δ := by
  have fx : ∀ {u D W cs Δ}, InvC m K.G u D W cs ∧ Mat m Δ cs → InvC m K.G u D W (fixC m cs) ∧ Mat m Δ (fixC m cs) := fun h => ⟨inv_ren hK.ren h.1, h.2.fix⟩
  induction h with
  | tt =>
    refine ⟨_, .tt, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq] at he
    backC ht at hr; cases hr; exact fx ⟨inv_nil, mat_nil⟩
  | ff =>
    refine ⟨_, .ff, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq] at he
    backS ht at hr; cases hr; exact fx ⟨inv_nil, mat_nil⟩
  | @cau e ts i hc =>
    have one : ∀ r, InvC m K.G .act (fun _ _ => False) (fun _ x => x ∈ Efc.Term.fvList ts) [{ trigger := Trigger.make (mkF .TT), effects := [.cau r ts], labels := [] }] :=
      fun r => inv_one (tok_tt rfl) (fun _ h => h.elim) ⟨rfl, fun v hv => hv⟩ ⟨by simp, fun cl hc => by
        rw [List.mem_singleton.1 hc]; exact ⟨rfl, by simp, fun e he => ⟨_, _, List.mem_singleton.1 he⟩⟩⟩
    rcases hK.c e hc with ⟨d, h1, h2⟩ | ⟨h1, p, h2, h3, h4⟩
    · have hm : (m.find e).isSome = true := by rw [h1]; rfl
      refine ⟨_, .letCau h1 h2, fun t ht hl cs d' he hr => ?_⟩
      cases d' <;> simp only [er, reduceCtorEq] at he
      backC ht at hr; simp only [h1, Option.map_some, Option.some.injEq] at hr
      subst hr; exact fx ⟨one _, mat_one ⟨rfl, rfl, fun h => (nomatch (h : false = true)), _, .inr ⟨hm, rfl⟩, .refl⟩ (ta_tt rfl)⟩
    · refine ⟨_, .cau h1 h2 h3 h4, fun t ht hl cs d' he hr => ?_⟩
      cases d' <;> simp only [er, reduceCtorEq] at he
      backC ht at hr
      simp only [h1, sig_ok h2, h2, h3, Option.isSome_some, Bool.and_self, if_true, Option.map_some, Option.some.injEq] at hr
      subst hr; exact fx ⟨one _, mat_one ⟨rfl, rfl, fun h => (nomatch (h : false = true)), _, .inl ⟨h1, rfl⟩, .refl⟩ (ta_tt rfl)⟩
  | @sup e ts i hs =>
    obtain ⟨hg, hs⟩ := hK.s e hs
    have one : ∀ ef, ef = Effect.sup e ts ∨ (∃ r, ef = Effect.cau r ts) → InvC m K.G .any (fun _ x => (ts.any (· == dummyVar x)) = true) (fun _ x => x ∈ Efc.Term.fvList ts)
        [{ trigger := Trigger.make (.mk (.pred e ts) i), effects := [ef], labels := [] }] := by
      intro ef hef
      refine inv_one ⟨n_mk.2 (by simp only [NF]), fun _ h => nomatch h⟩ (fun y hy => .inl (v_mk.2 ?_)) ?_ trivial
      · simp only [VF]; exact ⟨trivial, hg, hy⟩
      · rcases hef with rfl | ⟨r, rfl⟩ <;> exact ⟨rfl, fun v hv => hv⟩
    have at1 : TA (AC m (mkF (.pred e ts))) (Trigger.make (.mk (.pred e ts) i)) := ⟨ac_self (c := mkF (.pred e ts)), fun _ h => nomatch h⟩
    rcases hs with ⟨d, h1, h2⟩ | ⟨h1, p, h2, h3, h4⟩
    · refine ⟨_, .letSup h1 h2, fun t ht hl cs d' he hr => ?_⟩
      cases d' <;> simp only [er, reduceCtorEq] at he
      backS ht at hr; simp only [h1, Option.map_some, Option.some.injEq] at hr
      subst hr; exact fx ⟨one _ (.inr ⟨_, rfl⟩), mat_one ⟨rfl, rfl, fun _ => by rw [h1]; rfl, _, .inr ⟨by rw [h1]; rfl, rfl⟩, .refl⟩ at1⟩
    · refine ⟨_, .sup h1 h2 h3 h4, fun t ht hl cs d' he hr => ?_⟩
      cases d' <;> simp only [er, reduceCtorEq] at he
      backS ht at hr
      simp only [h1, sig_ok h2, h2, h3, Option.isSome_some, Bool.and_self, if_true, Option.map_some, Option.some.injEq] at hr
      subst hr; exact fx ⟨one _ (.inl rfl), mat_one ⟨rfl, rfl, rfl, h1, .refl⟩ at1⟩
  | @supE e ts i hs he =>
    obtain ⟨hg, hs⟩ := hK.s e hs
    have h1 := hK.e e he
    have one : InvC m K.G .nxt (fun _ x => (ts.any (· == dummyVar x)) = true) (fun _ x => x ∈ Efc.Term.fvList ts)
        [{ trigger := Trigger.make (.mk (.pred e ts) i), effects := [.sup e ts], labels := [] }] := by
      refine inv_one ⟨n_mk.2 (by simp only [NF]), fun _ h => nomatch h⟩ (fun y hy => .inl (v_mk.2 ?_)) ⟨rfl, fun v hv => hv⟩
        ⟨by simp, fun cl hc => by rw [List.mem_singleton.1 hc]; exact .inr ⟨e, ts, i, [], h1, rfl⟩⟩
      simp only [VF]; exact ⟨trivial, hg, hy⟩
    have at1 : TA (AC m (mkF (.pred e ts))) (Trigger.make (.mk (.pred e ts) i)) := ⟨ac_self (c := mkF (.pred e ts)), fun _ h => nomatch h⟩
    rcases hs with ⟨d, h1', -⟩ | ⟨-, p, h2, h3, h4⟩
    · rw [h1] at h1'; cases h1'
    · refine ⟨_, .sup h1 h2 h3 h4, fun t ht hl cs d' he hr => ?_⟩
      cases d' <;> simp only [er, reduceCtorEq] at he
      backS ht at hr
      simp only [h1, sig_ok h2, h2, h3, Option.isSome_some, Bool.and_self, if_true, Option.map_some, Option.some.injEq] at hr
      subst hr; exact fx ⟨one, mat_one ⟨rfl, rfl, rfl, h1, .refl⟩ at1⟩
  | @neg b u f D W i Δ _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .neg h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
    cases b
    · backS ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      exact fx (h2 _ ht.neg _ _ _ he h0)
    · backC ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      exact fx (h2 _ ht.neg _ _ _ he h0)
  | @label b u s f D W i Δ _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .label h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
    cases b
    · backS ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
      exact fx (have h := h2 _ ht _ _ _ he h9; ⟨inv_label h.1, h.2.label⟩)
    · backC ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
      exact fx (have h := h2 _ ht _ _ _ he h9; ⟨inv_label h.1, h.2.label⟩)
  | weaken _ hDW ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨d, h1, fun t ht hl cs d' he hr => ?_⟩
    have := h2 t ht hl cs d' he hr
    exact ⟨⟨fun cl hc => let ⟨i, c⟩ := this.1.1 cl hc; let ⟨j, hD, hW⟩ := hDW i; ⟨j, c.tok, fun y hy => c.q y (hD y hy), fun e he => ⟨(c.ev e he).1,
      fun v hv => hW v ((c.ev e he).2 v hv)⟩⟩, this.1.2⟩, this.2⟩
  | cond _ hl' ih =>
    obtain ⟨d, h1, h2⟩ := ih
    exact ⟨d, h1, fun t ht hl cs d' he hr => ⟨⟨(h2 t ht hl cs d' he hr).1.1, (h2 t ht hl cs d' he hr).1.2.le hl'⟩, (h2 t ht hl cs d' he hr).2⟩⟩
  | andAll Δ hne _ ih =>
    obtain ⟨ds, h1, h2⟩ := has_listD ih
    refine ⟨_, .andAll h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.all.injEq] at he
    subst he
    backC ht at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    split at h0
    · obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
      exact fx ⟨inv_list hne ht (h2.imp fun _ _ h t a b c d e f => (h t a b c d e f).1) ‹_› h9, mat_list ht (h2.imp fun _ _ h t a b c d e f => (h t a b c d e f).2) h9⟩
    · cases h0
  | orAll Δ hne _ ih =>
    obtain ⟨ds, h1, h2⟩ := has_listD ih
    refine ⟨_, .orAll h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.all.injEq] at he
    subst he
    backS ht at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    split at h0
    · obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
      exact fx ⟨inv_list hne ht (h2.imp fun _ _ h t a b c d e f => (h t a b c d e f).1) ‹_› h9, mat_list ht (h2.imp fun _ _ h t a b c d e f => (h t a b c d e f).2) h9⟩
    · cases h0
  | @orOne fs f k D W i Δ hk _ hn ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .orOne hk h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.pick.injEq] at he
    obtain ⟨rfl, he⟩ := he
    backC ht at hr
    simp only [hk] at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
    have h := h2 _ ht _ _ _ he h9
    refine fx ⟨inv_filter h.1 (fun o ho => ?_) fun _ y hy => hy.imp id fun ⟨j, g, hj, hg, hv⟩ =>
      ⟨_, List.mem_map.2 ⟨g, others.2 j g hj hg, rfl⟩, v_neg.2 hv⟩, h.2.filter fun o ho => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ho; exact List.mem_map.2 ⟨g, mem_without hg, rfl⟩⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ho
    obtain ⟨j, hj, hg⟩ := others.1 g hg
    exact n_neg (hn j g hj hg)
  | @andOne fs f k D W i Δ hk _ hn ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .andOne hk h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.pick.injEq] at he
    obtain ⟨rfl, he⟩ := he
    backS ht at hr
    simp only [hk] at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
    have h := h2 _ ht _ _ _ he h9
    refine fx ⟨inv_filter h.1 (fun o ho => ?_) fun _ y hy => hy.imp id fun ⟨j, g, hj, hg, hv⟩ =>
      ⟨_, others.2 j g hj hg, hv⟩, h.2.filter fun o ho => mem_without ho⟩
    obtain ⟨j, hj, hg⟩ := others.1 o ho
    exact hn j o hj hg
  | impL _ hn ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .impL h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.pick.injEq] at he
    obtain ⟨rfl, he⟩ := he
    backC ht at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
    have h := h2 _ ht.neg _ _ _ he h9
    exact fx ⟨inv_filter h.1 (fun o ho => by rw [List.mem_singleton.1 ho]; exact n_neg hn) fun _ y hy =>
      hy.imp id fun hv => ⟨_, .head _, v_neg.2 hv⟩, h.2.filter fun o ho => ho⟩
  | impR _ hn ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .impR h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.pick.injEq] at he
    obtain ⟨rfl, he⟩ := he
    backC ht at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
    have h := h2 _ ht _ _ _ he h9
    exact fx ⟨inv_filter h.1 (fun o ho => by rw [List.mem_singleton.1 ho]; exact hn) fun _ y hy =>
      hy.imp id fun hv => ⟨_, .head _, hv⟩, h.2.filter fun o ho => ho⟩
  | impAll _ _ ih ih' =>
    obtain ⟨d, h1, h2⟩ := ih
    obtain ⟨d1, h3, h4⟩ := ih'
    refine ⟨_, .impAll h1 h3, fun t ht hl cs d' he hr => ?_⟩
    cases d' with
    | all ds =>
      rw [er, Deriv.all.injEq] at he
      match ds, he with
      | [a, a'], he =>
        simp only [erL, List.cons.injEq, and_true] at he
        backS ht at hr
        obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
        split at h0
        · rename_i c1 c2 e1 e2
          cases h0
          exact fx (have a := h2 _ ht.neg _ _ _ he.1 e1; have b := h4 _ ht _ _ _ he.2 e2; ⟨inv_append a.1 b.1, a.2.append b.2⟩)
        · cases h0
    | _ => simp only [er, reduceCtorEq] at he
  | @exC x u g g' D W i Δ hs _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .exC hs h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
    backC ht at hr
    rw [hs] at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact fx (h2 _ ht _ _ _ he h0)
  | exS _ hW ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .exS h1 fun t ht hl cs d' he hr => ?_, fun t ht hl cs d' he hr => ?_⟩
    · obtain ⟨cls, h3, -⟩ := inv_quant h21 hK.g (h2 t ht hl cs d' he hr).1 hW
      exact ⟨cls, h3⟩
    · cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
      backS ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨c1, h0, h5⟩ := Option.bind_eq_some_iff.1 h0
      obtain ⟨cls, h3, h4⟩ := inv_quant h21 hK.g (h2 _ ht _ _ _ he h0).1 hW
      change quantCls ctx m true _ c1 = some c0 at h5
      have h6 := (h2 _ ht _ _ _ he h0).2.quant h21 h5
      rw [h3] at h5; cases h5
      exact fx ⟨h4, h6⟩
  | @ev I g u D W i Δ _ hk ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .evC h1 fun t ht hl cs d' he hr held => ?_, fun t ht hl cs d' he hr => ?_⟩
    · obtain ⟨cls, h3, -⟩ := inv_ev (i := I) (j := setB ctx.b I) true held (h2 t ht hl cs d' he hr).1 hk
      exact ⟨cls, h3⟩
    · cases d' <;> simp only [er, reduceCtorEq, Deriv.ev.injEq, true_and] at he
      rename_i held d0
      backC ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      split at h0
      · cases h0
      · obtain ⟨c1, h0, h5⟩ := Option.bind_eq_some_iff.1 h0
        obtain ⟨cls, h3, h4⟩ := inv_ev (i := I) (j := setB ctx.b I) true held (h2 _ ht _ _ _ he h0).1 hk
        change evPart I (setB ctx.b I) held true c1 = some c0 at h5
        have h6 := (h2 _ ht _ _ _ he h0).2.ev (h2 _ ht _ _ _ he h0).1 hk h5
        rw [h3] at h5; cases h5
        exact fx ⟨h4, h6⟩
  | @alw I g u D W i Δ _ hk ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .alwS h1 fun t ht hl cs d' he hr held => ?_, fun t ht hl cs d' he hr => ?_⟩
    · obtain ⟨cls, h3, -⟩ := inv_ev (i := I) (j := setB ctx.b I) true held (h2 t ht hl cs d' he hr).1 hk
      exact ⟨cls, h3⟩
    · cases d' <;> simp only [er, reduceCtorEq, Deriv.ev.injEq, true_and] at he
      rename_i held d0
      backS ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      split at h0
      · cases h0
      · obtain ⟨c1, h0, h5⟩ := Option.bind_eq_some_iff.1 h0
        obtain ⟨cls, h3, h4⟩ := inv_ev (i := I) (j := setB ctx.b I) true held (h2 _ ht _ _ _ he h0).1 hk
        change evPart I (setB ctx.b I) held true c1 = some c0 at h5
        have h6 := (h2 _ ht _ _ _ he h0).2.ev (h2 _ ht _ _ _ he h0).1 hk h5
        rw [h3] at h5; cases h5
        exact fx ⟨h4, h6⟩
  | @next I g D W i Δ hz hc _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .nextC hz hc h1 fun t ht hl cs d' he hr => ?_, fun t ht hl cs d' he hr => ?_⟩
    · obtain ⟨cls, h3, h4, -⟩ := inv_next (is := nextIs ctx I g) (h2 t ht hl cs d' he hr).1
      exact ⟨cls, h3, h4⟩
    · cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
      rename_i d0
      backC ht at hr
      rw [if_pos hz] at hr
      change Option.map _ (if (!chainC I g) = true then none else ((replay (At ctx hl) m t (lastNext g) d0).bind (nextCls (nextIs ctx I g))).bind
          fun cls => if cls.isEmpty then none else some cls) = _ at hr
      rw [hc, if_neg (by decide)] at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨c1, h0, h5⟩ := Option.bind_eq_some_iff.1 h0
      obtain ⟨c2, h0, h6⟩ := Option.bind_eq_some_iff.1 h0
      obtain ⟨cls, h3, h7, h4⟩ := inv_next (is := nextIs ctx I g) (h2 _ ht _ _ _ he h0).1
      have h8 := (h2 _ ht _ _ _ he h0).2.next (h2 _ ht _ _ _ he h0).1 h6
      rw [h3] at h6; cases h6
      rw [h7] at h5; cases h5
      exact fx ⟨h4, h8⟩
  | @nextS I g D W i Δ hz hc _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .nextS hz hc h1 fun t ht hl cs d' he hr => ?_, fun t ht hl cs d' he hr => ?_⟩
    · obtain ⟨cls, h3, h4, -⟩ := inv_next (is := nextIs ctx I g) (h2 t ht hl cs d' he hr).1
      exact ⟨cls, h3⟩
    · cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
      rename_i d0
      backS ht at hr
      rw [if_pos hz] at hr
      change Option.map _ (if (!chainS I g) = true then none else (replay (At ctx hl) m t (lastNext g) d0).bind (nextCls (nextIs ctx I g))) = _ at hr
      rw [hc, if_neg (by decide)] at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨c2, h0, h6⟩ := Option.bind_eq_some_iff.1 h0
      obtain ⟨cls, h3, h7, h4⟩ := inv_next (is := nextIs ctx I g) (h2 _ ht _ _ _ he h0).1
      have h8 := (h2 _ ht _ _ _ he h0).2.next (h2 _ ht _ _ _ he h0).1 h6
      rw [h3] at h6; cases h6
      exact fx ⟨h4, h8⟩
  | @untilEv I g h u D W i Δ hg _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .untilEv hg h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
    backC ht at hr
    obtain ⟨gf, gi⟩ := g
    simp only [F.form] at hg
    subst hg
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact fx (h2 _ ht _ _ _ he h0)
  | @untilNow I g h u D W i Δ hg hz _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .untilNow hg hz h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
    backC ht at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨gf, gi⟩ := g
    simp only [F.form] at hg
    dsimp only at h0
    split at h0
    · exact absurd rfl hg
    · rw [if_pos hz] at h0; exact fx (h2 _ ht _ _ _ he h0)
  | @untilBoth I g h u D W i Δ hz _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .untilBoth hz h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
    backS ht at hr
    rw [if_pos hz] at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact fx (h2 _ ht _ _ _ he h0)
  | @untilLeft I g h u D W i Δ hz _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .untilLeft hz h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
    backS ht at hr
    rw [if_neg (by rw [hz]; decide)] at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact fx (h2 _ ht _ _ _ he h0)
end GuardKeep
