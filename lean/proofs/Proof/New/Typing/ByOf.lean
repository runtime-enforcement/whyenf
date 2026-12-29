/-
  **What `by_ofD` (ByD.lean) needs**: `Names`, what the names are for the compiler's lets; and `InvC` through the rules that put clauses together.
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
  e : ∀ e, K.E e → m.find e = none
  ren : ∀ pol r, K.G r → K.G (fixPredicateNames m pol r)
  c : ∀ e, K.C e → (∃ d, m.find e = some d ∧ GoodC d.cauSols) ∨ m.find e = none ∧ ∃ p, ctx.sg.find? e = some (.pred p) ∧ p.enftype.isCausable = true ∧ CC.C (evC e p.enftype Enftype.caubot)
  s : ∀ e, K.S e → K.G e ∧ ((∃ d, m.find e = some d ∧ GoodC d.supSols) ∨
    m.find e = none ∧ ∃ p, ctx.sg.find? e = some (.pred p) ∧ p.enftype.isSuppressable = true ∧ CC.C (evC e p.enftype Enftype.sup))


variable {ctx : Ctx} {m : LetMap} {K : Caps}

theorem inv_one {G} {D W : Nat → TVar → Prop} {tr : Trigger} {e : Effect} {u : Kind} (ht : Tok true tr) (hq : ∀ y, D 0 y → Q G y true tr)
    (he : evS e = false ∧ ∀ v ∈ evv e, W 0 v) (hu : u.Holds m [{ trigger := tr, effects := [e], labels := [] }]) :
    InvC m G u D W [{ trigger := tr, effects := [e], labels := [] }] := by
  refine ⟨fun cl hc => ?_, hu⟩
  rw [List.mem_singleton.1 hc]
  exact ⟨0, ht, hq, fun x hx => by rw [List.mem_singleton.1 hx]; exact he⟩
theorem inv_nil {G W} : InvC m G .free (fun _ _ => False) W [{ trigger := Trigger.make (mkF .TT), effects := [], labels := [] }] := by
  refine ⟨fun cl hc => ?_, fun cl hc => ?_⟩
  · rw [List.mem_singleton.1 hc]
    exact ⟨0, tok_tt rfl, fun _ h => h.elim, fun x hx => nomatch hx⟩
  · rw [List.mem_singleton.1 hc]; exact ⟨rfl, fun _ h => nomatch h⟩

theorem Kind.Holds.map {u : Kind} {cs : List Clause} {f : Clause → Clause} (h : u.Holds m cs) (h1 : ∀ cl, Fr cl → Fr (f cl)) (h2 : ∀ cl, Un cl → Un (f cl))
    (h3 : ∀ cl, Nx m cl → Nx m (f cl)) : u.Holds m (cs.map f) := by
  cases u with
  | any => trivial
  | free => intro cl hc; obtain ⟨c, h0, rfl⟩ := List.mem_map.1 hc; exact h1 c (h c h0)
  | act => exact ⟨fun h0 => h.1 (List.map_eq_nil_iff.1 h0), fun cl hc => by obtain ⟨c, h0, rfl⟩ := List.mem_map.1 hc; exact h2 c (h.2 c h0)⟩
  | nxt => exact ⟨fun h0 => h.1 (List.map_eq_nil_iff.1 h0), fun cl hc => by obtain ⟨c, h0, rfl⟩ := List.mem_map.1 hc; exact h3 c (h.2 c h0)⟩
theorem Kind.Holds.flat {u : Kind} {css : List (List Clause)} (hn : css ≠ []) (h : ∀ cs ∈ css, u.Holds m cs) : u.Holds m css.flatten := by
  have ne : (∀ cs ∈ css, cs ≠ []) → css.flatten ≠ [] := fun h1 h0 => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hn; exact h1 c hc (List.flatten_eq_nil_iff.1 h0 c hc)
  cases u with
  | any => trivial
  | free => intro cl hc; obtain ⟨c, h1, h2⟩ := List.mem_flatten.1 hc; exact h c h1 cl h2
  | act => exact ⟨ne fun cs hc => (h cs hc).1, fun cl hc => by obtain ⟨c, h1, h2⟩ := List.mem_flatten.1 hc; exact (h c h1).2 cl h2⟩
  | nxt => exact ⟨ne fun cs hc => (h cs hc).1, fun cl hc => by obtain ⟨c, h1, h2⟩ := List.mem_flatten.1 hc; exact (h c h1).2 cl h2⟩

theorem inv_label {G u D W cs} {s : String} (h : InvC m G u D W cs) : InvC m G u D W (cs.map fun cl => { cl with labels := s :: cl.labels }) := by
  refine ⟨fun cl hc => ?_, h.2.map (fun _ h => h) (fun _ h => h) fun cl h => ?_⟩
  · obtain ⟨c, h0, rfl⟩ := List.mem_map.1 hc; obtain ⟨ix, this⟩ := h.1 c h0; exact ⟨ix, this.tok, this.q, this.ev⟩
  · rcases h with h | ⟨e, ts, i, ls, hm, rfl⟩
    · exact .inl h
    · exact .inr ⟨e, ts, i, s :: ls, hm, rfl⟩

theorem inv_append {G u D W cs cs'} (h : InvC m G u D W cs) (h' : InvC m G u D W cs') : InvC m G u D W (cs ++ cs') :=
  ⟨fun cl hc => (List.mem_append.1 hc).elim (h.1 cl) (h'.1 cl), by
    have := Kind.Holds.flat (m := m) (u := u) (css := [cs, cs']) (by simp) fun c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h.2
      · rw [List.mem_singleton.1 hc]; exact h'.2
    simpa using this⟩

/-- `replay` on all formulas of a list. -/
theorem inv_list {G b u D W t hl} {fs : List TF} (hne : fs ≠ []) {ds' : List Deriv} {cs} (ht : Pol b t)
    (h : List.Forall₂ (fun f d => Clauses ctx m b f d (InvC m G u D W)) fs (erL ds')) (hlen : fs.length = ds'.length)
    (hr : ((fs.zip ds').attach.mapM fun (x : {x // x ∈ fs.zip ds'}) => replay (At ctx hl) m t x.1.1 x.1.2) = some cs) : InvC m G u D W cs.flatten := by
  rw [mapM_attach' (fs.zip ds') fun x => replay (At ctx hl) m t x.1 x.2] at hr
  have key : ∀ x ∈ fs.zip ds', Clauses ctx m b x.1 (er x.2) (InvC m G u D W) := by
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
  have hall : ∀ c ∈ cs, InvC m G u D W c := by
    intro c hc
    obtain ⟨x, hx, e⟩ := optM_mem hr c hc
    exact key x hx t ht hl c x.2 rfl e
  refine ⟨fun cl hc => ?_, .flat ?_ fun c hc => (hall c hc).2⟩
  · obtain ⟨c, h1, h2⟩ := List.mem_flatten.1 hc; exact (hall c h1).1 cl h2
  · have hz : fs.zip ds' ≠ [] := by
      cases fs with
      | nil => exact absurd rfl hne
      | cons f fs => cases ds' with
        | nil => simp at hlen
        | cons d ds => simp
    exact optM_ne hz hr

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

end GuardKeep
