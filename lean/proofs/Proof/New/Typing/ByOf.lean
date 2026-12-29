/-
  **C10: what `Ty` types, `aux` has a derivation for**, and its clauses are as `Ty` says.
-/
import Proof.New.Typing.Clause
import Proof.New.Typing.Ty
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf AuxAll AuxRules
namespace GuardKeep
variable [CC]

/-- The names are what `Caps` says, for the compiler's lets `m`; what may be caused or suppressed has a solution whose constraint is as
    `CC` wants it. -/
structure Names (ctx : Ctx) (m : LetMap) (K : Caps) : Prop where
  g : ∀ r, K.G r → Gq m ctx.allowTable r
  ren : ∀ pol r, K.G r → K.G (fixPredicateNames m pol r)
  c : ∀ e, K.C e → (∃ d, m.find e = some d ∧ GoodC d.cauSols) ∨ m.find e = none ∧ ∃ p, ctx.sg.find? e = some (.pred p) ∧ p.enftype.isCausable = true ∧ CC.C (evC e p.enftype Enftype.caubot)
  s : ∀ e, K.S e → K.G e ∧ ((∃ d, m.find e = some d ∧ GoodC d.supSols) ∨
    m.find e = none ∧ ∃ p, ctx.sg.find? e = some (.pred p) ∧ p.enftype.isSuppressable = true ∧ CC.C (evC e p.enftype Enftype.sup))

/-- A derivation whose clauses are as in `InvC`. -/
def Has (ctx : Ctx) (m : LetMap) (G : String → Prop) (b u : Bool) (f : TF) (D W : Nat → TVar → Prop) : Prop :=
  ∃ d, By ctx m b f d ∧ Clauses ctx m b f d (InvC G u D W)

local macro "backC" ht:term " at " h:ident : tactic => `(tactic| (unfold replay at $h:ident; simp only [($ht).cau.1, ($ht).cau.2, F.form] at $h:ident))
local macro "backS" ht:term " at " h:ident : tactic => `(tactic| (unfold replay at $h:ident; simp only [($ht).sup.1, ($ht).sup.2, F.form] at $h:ident))

variable {ctx : Ctx} {m : LetMap} {K : Caps}

theorem inv_one {G} {D W : Nat → TVar → Prop} {tr : Trigger} {e : Effect} {u : Bool} (ht : Tok true tr) (hq : ∀ y, D 0 y → Q G y true tr)
    (he : evS e = false ∧ ∀ v ∈ evv e, W 0 v) (hu : u = true → Un { trigger := tr, effects := [e], labels := [] }) :
    InvC G u D W [{ trigger := tr, effects := [e], labels := [] }] := by
  refine ⟨fun cl hc => ?_, fun h => ⟨by simp, fun cl hc => ?_⟩⟩ <;> rw [List.mem_singleton.1 hc]
  · exact ⟨0, ht, hq, fun x hx => by rw [List.mem_singleton.1 hx]; exact he⟩
  · exact hu h
theorem inv_nil {G W} : InvC G false (fun _ _ => False) W [{ trigger := Trigger.make (mkF .TT), effects := [], labels := [] }] := by
  refine ⟨fun cl hc => ?_, fun h => absurd h (by decide)⟩
  rw [List.mem_singleton.1 hc]
  exact ⟨0, tok_tt rfl, fun _ h => h.elim, fun x hx => nomatch hx⟩

theorem inv_label {G u D W cs} {s : String} (h : InvC G u D W cs) : InvC G u D W (cs.map fun cl => { cl with labels := s :: cl.labels }) := by
  refine ⟨fun cl hc => ?_, fun hu => ⟨fun h0 => (h.2 hu).1 (List.map_eq_nil_iff.1 h0), fun cl hc => ?_⟩⟩
  · obtain ⟨c, h0, rfl⟩ := List.mem_map.1 hc; obtain ⟨ix, this⟩ := h.1 c h0; exact ⟨ix, this.tok, this.q, this.ev⟩
  · obtain ⟨c, h0, rfl⟩ := List.mem_map.1 hc; exact (h.2 hu).2 c h0

theorem inv_append {G u D W cs cs'} (h : InvC G u D W cs) (h' : InvC G u D W cs') : InvC G u D W (cs ++ cs') :=
  ⟨fun cl hc => (List.mem_append.1 hc).elim (h.1 cl) (h'.1 cl), fun hu => ⟨fun h0 => (h.2 hu).1 (List.append_eq_nil_iff.1 h0).1,
    fun cl hc => (List.mem_append.1 hc).elim ((h.2 hu).2 cl) ((h'.2 hu).2 cl)⟩⟩

/-- `replay` on all formulas of a list. -/
theorem inv_list {G b u D W t hl} {fs : List TF} (hne : fs ≠ []) {ds' : List Deriv} {cs} (ht : Pol b t)
    (h : List.Forall₂ (fun f d => Clauses ctx m b f d (InvC G u D W)) fs (erL ds')) (hlen : fs.length = ds'.length)
    (hr : ((fs.zip ds').attach.mapM fun (x : {x // x ∈ fs.zip ds'}) => replay (At ctx hl) m t x.1.1 x.1.2) = some cs) : InvC G u D W cs.flatten := by
  rw [mapM_attach' (fs.zip ds') fun x => replay (At ctx hl) m t x.1 x.2] at hr
  have key : ∀ x ∈ fs.zip ds', Clauses ctx m b x.1 (er x.2) (InvC G u D W) := by
    clear hr hlen hne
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
  have hall : ∀ c ∈ cs, InvC G u D W c := by
    intro c hc
    obtain ⟨x, hx, e⟩ := optM_mem hr c hc
    exact key x hx t ht hl c x.2 rfl e
  refine ⟨fun cl hc => ?_, fun hu => ⟨fun h0 => ?_, fun cl hc => ?_⟩⟩
  · obtain ⟨c, h1, h2⟩ := List.mem_flatten.1 hc; exact (hall c h1).1 cl h2
  · have hz : fs.zip ds' ≠ [] := by
      cases fs with
      | nil => exact absurd rfl hne
      | cons f fs => cases ds' with
        | nil => simp at hlen
        | cons d ds => simp
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (optM_ne hz hr)
    exact ((hall c hc).2 hu).1 (List.flatten_eq_nil_iff.1 h0 c hc)
  · obtain ⟨c, h1, h2⟩ := List.mem_flatten.1 hc; exact ((hall c h1).2 hu).2 cl h2

theorem has_list {G b u D W} : ∀ {fs : List TF}, (∀ f ∈ fs, Has ctx m G b u f D W) →
    ∃ ds, List.Forall₂ (By ctx m b) fs ds ∧ List.Forall₂ (fun f d => Clauses ctx m b f d (InvC G u D W)) fs ds
  | [], _ => ⟨[], .nil, .nil⟩
  | f :: fs, h => by
    obtain ⟨d, h1, h2⟩ := h f (.head _)
    obtain ⟨ds, h3, h4⟩ := has_list fun g hg => h g (.tail _ hg)
    exact ⟨d :: ds, .cons h1 h3, .cons h2 h4⟩

/-- The other formulas of a list. -/
theorem others {fs : List TF} {k : Nat} : (∀ g ∈ (fs.take k).reverse ++ fs.drop (k + 1), ∃ j, j ≠ k ∧ fs[j]? = some g) ∧
    ∀ (j : Nat) (g : TF), j ≠ k → fs[j]? = some g → g ∈ (fs.take k).reverse ++ fs.drop (k + 1) := by
  constructor
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 (List.mem_reverse.1 hg)
      exact ⟨j, by omega, List.getElem?_eq_getElem (by omega)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hg
      exact ⟨k + 1 + j, by omega, List.getElem?_eq_getElem (by omega)⟩
  · intro j g hj hg
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    rcases Nat.lt_or_gt_of_ne hj with h | h
    · exact List.mem_append_left _ (List.mem_reverse.2 (List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩))
    · exact List.mem_append_right _ (List.mem_drop_iff_getElem.2 ⟨j - (k + 1), by omega, by congr 1; omega⟩)

theorem v_neg {G x} {f : TF} : V G x true (negF f) ↔ V G x false f := by
  unfold negF mkF; rw [v_mk]; simp only [VF, Bool.not_true]
theorem n_neg {f : TF} (h : N false f) : N true (negF f) := by
  unfold negF mkF; rw [n_mk]; simpa only [NF, Bool.not_true] using h

/-- **C10.** `h21`: `p21` of Trig.lean. -/
theorem by_of (h21 : quantStep ctx m true = quantStepC ctx m true) (hK : Names ctx m K) {b u f D W} (h : Ty K b u f D W) :
    Has ctx m K.G b u f D W := by
  have fx : ∀ {u D W cs}, InvC K.G u D W cs → InvC K.G u D W (fixC m cs) := fun h => inv_ren hK.ren h
  induction h with
  | tt =>
    refine ⟨_, .tt, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq] at he
    backC ht at hr; cases hr; exact fx inv_nil
  | ff =>
    refine ⟨_, .ff, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq] at he
    backS ht at hr; cases hr; exact fx inv_nil
  | @cau e ts u i hc =>
    have one : ∀ r, InvC K.G u (fun _ _ => False) (fun _ x => x ∈ Efc.Term.fvList ts) [{ trigger := Trigger.make (mkF .TT), effects := [.cau r ts], labels := [] }] :=
      fun r => inv_one (tok_tt rfl) (fun _ h => h.elim) ⟨rfl, fun v hv => hv⟩ fun _ => ⟨rfl, by simp, fun e he => ⟨_, _, List.mem_singleton.1 he⟩⟩
    rcases hK.c e hc with ⟨d, h1, h2⟩ | ⟨h1, p, h2, h3, h4⟩
    · refine ⟨_, .letCau h1 h2, fun t ht hl cs d' he hr => ?_⟩
      cases d' <;> simp only [er, reduceCtorEq] at he
      backC ht at hr; simp only [h1, Option.map_some, Option.some.injEq] at hr
      subst hr; exact fx (one _)
    · refine ⟨_, .cau h1 h2 h3 h4, fun t ht hl cs d' he hr => ?_⟩
      cases d' <;> simp only [er, reduceCtorEq] at he
      backC ht at hr
      simp only [h1, sig_ok h2, h2, h3, Option.isSome_some, Bool.and_self, if_true, Option.map_some, Option.some.injEq] at hr
      subst hr; exact fx (one _)
  | @sup e ts i hs =>
    obtain ⟨hg, hs⟩ := hK.s e hs
    have one : ∀ ef, ef = Effect.sup e ts ∨ (∃ r, ef = Effect.cau r ts) → InvC K.G false (fun _ x => (ts.any (· == dummyVar x)) = true) (fun _ x => x ∈ Efc.Term.fvList ts)
        [{ trigger := Trigger.make (.mk (.pred e ts) i), effects := [ef], labels := [] }] := by
      intro ef hef
      refine inv_one ⟨n_mk.2 (by simp only [NF]), fun _ h => nomatch h⟩ (fun y hy => .inl (v_mk.2 ?_)) ?_ fun h => absurd h (by decide)
      · simp only [VF]; exact ⟨trivial, hg, hy⟩
      · rcases hef with rfl | ⟨r, rfl⟩ <;> exact ⟨rfl, fun v hv => hv⟩
    rcases hs with ⟨d, h1, h2⟩ | ⟨h1, p, h2, h3, h4⟩
    · refine ⟨_, .letSup h1 h2, fun t ht hl cs d' he hr => ?_⟩
      cases d' <;> simp only [er, reduceCtorEq] at he
      backS ht at hr; simp only [h1, Option.map_some, Option.some.injEq] at hr
      subst hr; exact fx (one _ (.inr ⟨_, rfl⟩))
    · refine ⟨_, .sup h1 h2 h3 h4, fun t ht hl cs d' he hr => ?_⟩
      cases d' <;> simp only [er, reduceCtorEq] at he
      backS ht at hr
      simp only [h1, sig_ok h2, h2, h3, Option.isSome_some, Bool.and_self, if_true, Option.map_some, Option.some.injEq] at hr
      subst hr; exact fx (one _ (.inl rfl))
  | @neg b u f D W i _ ih =>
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
  | @label b u s f D W i _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .label h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
    cases b
    · backS ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
      exact fx (inv_label (h2 _ ht _ _ _ he h9))
    · backC ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
      exact fx (inv_label (h2 _ ht _ _ _ he h9))
  | weaken _ hDW ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨d, h1, fun t ht hl cs d' he hr => ?_⟩
    have := h2 t ht hl cs d' he hr
    exact ⟨fun cl hc => let ⟨i, c⟩ := this.1 cl hc; let ⟨j, hD, hW⟩ := hDW i; ⟨j, c.tok, fun y hy => c.q y (hD y hy), fun e he => ⟨(c.ev e he).1,
      fun v hv => hW v ((c.ev e he).2 v hv)⟩⟩, this.2⟩
  | cond _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    exact ⟨d, h1, fun t ht hl cs d' he hr => ⟨(h2 t ht hl cs d' he hr).1, fun h => absurd h (by decide)⟩⟩
  | andAll hne _ ih =>
    obtain ⟨ds, h1, h2⟩ := has_list ih
    refine ⟨_, .andAll h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.all.injEq] at he
    subst he
    backC ht at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    split at h0
    · obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
      exact fx (inv_list hne ht h2 ‹_› h9)
    · cases h0
  | orAll hne _ ih =>
    obtain ⟨ds, h1, h2⟩ := has_list ih
    refine ⟨_, .orAll h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.all.injEq] at he
    subst he
    backS ht at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    split at h0
    · obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
      exact fx (inv_list hne ht h2 ‹_› h9)
    · cases h0
  | @orOne fs f k D W i hk _ hn ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .orOne hk h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.pick.injEq] at he
    obtain ⟨rfl, he⟩ := he
    backC ht at hr
    simp only [hk] at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
    refine fx (inv_filter (h2 _ ht _ _ _ he h9) (fun o ho => ?_) fun _ y hy => hy.imp id fun ⟨j, g, hj, hg, hv⟩ =>
      ⟨_, List.mem_map.2 ⟨g, others.2 j g hj hg, rfl⟩, v_neg.2 hv⟩)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ho
    obtain ⟨j, hj, hg⟩ := others.1 g hg
    exact n_neg (hn j g hj hg)
  | @andOne fs f k D W i hk _ hn ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .andOne hk h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.pick.injEq] at he
    obtain ⟨rfl, he⟩ := he
    backS ht at hr
    simp only [hk] at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
    refine fx (inv_filter (h2 _ ht _ _ _ he h9) (fun o ho => ?_) fun _ y hy => hy.imp id fun ⟨j, g, hj, hg, hv⟩ =>
      ⟨_, others.2 j g hj hg, hv⟩)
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
    exact fx (inv_filter (h2 _ ht.neg _ _ _ he h9) (fun o ho => by rw [List.mem_singleton.1 ho]; exact n_neg hn) fun _ y hy =>
      hy.imp id fun hv => ⟨_, .head _, v_neg.2 hv⟩)
  | impR _ hn ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .impR h1, fun t ht hl cs d' he hr => ?_⟩
    cases d' <;> simp only [er, reduceCtorEq, Deriv.pick.injEq] at he
    obtain ⟨rfl, he⟩ := he
    backC ht at hr
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
    exact fx (inv_filter (h2 _ ht _ _ _ he h9) (fun o ho => by rw [List.mem_singleton.1 ho]; exact hn) fun _ y hy =>
      hy.imp id fun hv => ⟨_, .head _, hv⟩)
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
          exact fx (inv_append (h2 _ ht.neg _ _ _ he.1 e1) (h4 _ ht _ _ _ he.2 e2))
        · cases h0
    | _ => simp only [er, reduceCtorEq] at he
  | @exC x u g g' D W i hs _ ih =>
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
    · obtain ⟨cls, h3, -⟩ := inv_quant h21 hK.g (h2 t ht hl cs d' he hr) hW
      exact ⟨cls, h3⟩
    · cases d' <;> simp only [er, reduceCtorEq, Deriv.one.injEq] at he
      backS ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨c1, h0, h5⟩ := Option.bind_eq_some_iff.1 h0
      obtain ⟨cls, h3, h4⟩ := inv_quant h21 hK.g (h2 _ ht _ _ _ he h0) hW
      change quantCls ctx m true _ c1 = some c0 at h5
      rw [h3] at h5; cases h5
      exact fx h4
  | @ev I g D W i _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .evC h1 fun t ht hl cs d' he hr held => ?_, fun t ht hl cs d' he hr => ?_⟩
    · obtain ⟨cls, h3, -⟩ := inv_ev (i := I) (j := setB ctx.b I) held (h2 t ht hl cs d' he hr)
      exact ⟨cls, h3⟩
    · cases d' <;> simp only [er, reduceCtorEq, Deriv.ev.injEq, true_and] at he
      rename_i held d0
      backC ht at hr
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      split at h0
      · cases h0
      · obtain ⟨c1, h0, h5⟩ := Option.bind_eq_some_iff.1 h0
        obtain ⟨cls, h3, h4⟩ := inv_ev (i := I) (j := setB ctx.b I) held (h2 _ ht _ _ _ he h0)
        change evPart I (setB ctx.b I) held false c1 = some c0 at h5
        rw [h3] at h5; cases h5
        exact fx h4
  | @next I g D W i hz hc _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨_, .nextC hz hc h1 fun t ht hl cs d' he hr => ?_, fun t ht hl cs d' he hr => ?_⟩
    · obtain ⟨cls, h3, h4, -⟩ := inv_next (is := nextIs ctx I g) (h2 t ht hl cs d' he hr)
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
      obtain ⟨cls, h3, h7, h4⟩ := inv_next (is := nextIs ctx I g) (h2 _ ht _ _ _ he h0)
      rw [h3] at h6; cases h6
      rw [h7] at h5; cases h5
      exact fx h4
end GuardKeep
