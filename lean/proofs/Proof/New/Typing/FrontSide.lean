/-
  **The names that the front end gives fit the typing** (for `Env` of Types.lean and `EndsOk` of Edges.lean): the LETs have different names, none of them
  is an event, a table for a deadline, a request, or another one with an ending; the events that are read are events of the signature.
-/
import Proof.New.Typing.Edges
import Proof.New.NoCircle
import Proof.New.Checks.Tags
import Proof.New.Checks.EventTags
import Proof.New.Checks.Events
import Proof.New.Checks.FreeFront
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf EnfflashVerified EnfflashVerified.LoadProof EnfflashVerified.LetMapOrder EnfflashVerified.FrontNames EnfflashVerified.FreeNames
open Efc.Pol (renameLets resugar lets names)
namespace GuardKeep

/-! ## No request -/

theorem pre_cut {a b c : Char} (ha : a ≠ '_') (hb : b ≠ '_') (hc : c ≠ '_') : ∀ {r u : List Char}, [a, b, c, '_'] <+: r ++ '_' :: u → [a, b, c, '_'] <+: r ++ ['_']
  | [], _, h => by simp only [List.nil_append, List.cons_prefix_cons] at h; exact absurd h.1 ha
  | [_], _, h => by simp only [List.nil_append, List.cons_append, List.cons_prefix_cons] at h; exact absurd h.2.1 hb
  | [_, _], _, h => by simp only [List.nil_append, List.cons_append, List.cons_prefix_cons] at h; exact absurd h.2.2.1 hc
  | [_, _, _], _, h => by simp only [List.nil_append, List.cons_append, List.cons_prefix_cons] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, by simp⟩
  | _ :: _ :: _ :: _ :: _, _, h => by simp only [List.cons_append, List.cons_prefix_cons] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, List.nil_prefix⟩

theorem not_res {n : String} : EF.reservedName n = false ↔ ¬ ['C', 'a', 'u', '_'] <+: n.toList ∧ ¬ ['S', 'u', 'p', '_'] <+: n.toList := by
  have h1 : "Cau_".toList = ['C', 'a', 'u', '_'] := rfl
  have h2 : "Sup_".toList = ['S', 'u', 'p', '_'] := rfl
  simp only [EF.reservedName, EF.san, EF.isPrefix, h1, h2, Bool.or_eq_false_iff, ← List.isPrefixOf_iff_prefix, Bool.not_eq_true]

/-- If `r_` does not begin with `Cau_` or `Sup_`, then no name that begins with `r_` does, and `r` does not. -/
theorem res_app {r u : String} (h : EF.reservedName (r ++ "_") = false) : EF.reservedName (r ++ "_" ++ u) = false ∧ EF.reservedName r = false := by
  have hu : (r ++ "_" ++ u).toList = r.toList ++ '_' :: u.toList := by simp [String.toList_append]
  have h_ : (r ++ "_").toList = r.toList ++ ['_'] := by simp [String.toList_append]
  rw [not_res, h_] at h
  refine ⟨not_res.2 (by rw [hu]; exact ⟨fun k => h.1 (pre_cut (by decide) (by decide) (by decide) k), fun k => h.2 (pre_cut (by decide) (by decide) (by decide) k)⟩),
    not_res.2 ⟨fun k => h.1 (k.trans (List.prefix_append _ _)), fun k => h.2 (k.trans (List.prefix_append _ _))⟩⟩

/-- After `renameLets`, no LET is `Cau` or `Sup`, or begins with `Cau_` or `Sup_`. -/
theorem lets_free {evs : List String} {φ φ' : MFOTL} (h : renameLets evs φ = some φ') {r : String} (hr : r ∈ lets φ') : EF.reservedName (r ++ "_") = false := by
  rcases FreshNames.lets_renamed h hr with ⟨k, -, rfl⟩ | ⟨-, h1⟩
  · simp [not_res, String.toList_append, List.cons_prefix_cons]
  · simp only [Efc.Pol.rename, Bool.or_eq_false_iff] at h1
    exact h1.1.1.1.2

theorem of_free {r x : String} (h : EF.reservedName (r ++ "_") = false) (ho : Of r x) {e : String} (he : e = "" ∨ e = "_pos" ∨ e = "_neg") :
    EF.reservedName (x ++ e) = false := by
  have pos : ∀ y : String, y ++ "_pos" = y ++ "_" ++ "pos" := fun y => by rw [String.append_assoc]; rfl
  have neg : ∀ y : String, y ++ "_neg" = y ++ "_" ++ "neg" := fun y => by rw [String.append_assoc]; rfl
  have base : ∀ {y : String}, EF.reservedName (y ++ "_") = false → EF.reservedName (y ++ e) = false := fun hy => by
    rcases he with rfl | rfl | rfl
    · rw [String.append_empty]; exact (res_app (u := "") hy).2
    · rw [pos]; exact (res_app hy).1
    · rw [neg]; exact (res_app hy).1
  have more : ∀ {y : String} (u : String), EF.reservedName (y ++ "_") = false → EF.reservedName (y ++ "_" ++ u ++ "_") = false := fun u hy => by
    rw [String.append_assoc]; exact (res_app hy).1
  obtain ⟨y, hy, hx⟩ := ho
  have h1 : EF.reservedName (y ++ "_") = false := by
    rcases hy with rfl | ⟨k, rfl⟩
    · exact h
    · rw [show s!"{r}_{k}" = r ++ "_" ++ toString k by simp [toString]]; exact more _ h
  rcases hx with rfl | rfl
  · exact base h1
  · exact base (by rw [show ddName y = y ++ "_" ++ "dd" by simp only [ddName, String.append_assoc]; rfl]; exact more _ h1)

/-- `front` accepts no signature with an event that has the name of a request. -/
theorem sig_free {ps : Efc.Pol.PSig} {ψ : MFOTL} {s : Efc.Sig} {f : Formula} (h : Efc.Pol.front ps ψ = .ok (s, f)) :
    ∀ e ∈ s.eventNames, EF.reservedName e = false := by
  unfold Efc.Pol.front at h
  dsimp only at h
  obtain ⟨s0, -, h⟩ := Enf.except_bind_ok h
  generalize Efc.Pol.readable s0 = s1 at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rename_i hn
  have e : s = s1 := by
    clear hn
    repeat' first
      | (split at h)
      | (rw [pure_bind] at h)
      | (exact absurd h (Front.throw_bind_ne _ _ _))
    all_goals first
      | cases h
      | (obtain ⟨g, hg, h⟩ := Enf.except_bind_ok h; cases h; rfl)
  subst e
  intro e he
  have := List.find?_eq_none.1 (Option.eq_none_iff_forall_not_mem.2 fun a ha => hn a ha) e (List.mem_append_right _ he)
  simpa using this

/-- The events that the LETs and the formula read. -/
def Rd (lf : LFormula TVar) (e : String) : Prop := allRead lf e ∧ e ∉ nms lf.lets

/-- What `Env` and `EndsOk` ask of the names. -/
structure NameSide (ctx : Ctx) (lf : LFormula TVar) : Prop where
  nodup : (nms lf.lets).Nodup
  parts : ∀ r ∈ lf.lets, ∀ e, e = "_pos" ∨ e = "_neg" → r.name ++ e ∉ nms lf.lets
  notres : ∀ r ∈ lf.lets, EF.reservedName r.name = false
  held : ∀ r ∈ lf.lets, ∀ j, start ctx ≤ j → r.name ≠ heldName j
  hash : ∀ r ∈ lf.lets, '#' ∉ r.name.toList
  ev : ∀ e, Rd lf e → (∃ p, ctx.sg.find? e = some (.pred p)) ∧ (∀ j, start ctx ≤ j → e ≠ heldName j) ∧ EF.reservedName e = false ∧ '#' ∉ e.toList
  ends : EndsOk lf.lets (Rd lf)
  order : letsScoped lf.lets = true
  keep : LetMapOrder.NamesOk (start ctx) lf

/-- **The names of an accepted front end fit**, if no event of the signature has a `#` in its name. -/
theorem front_side {ps : Efc.Pol.PSig} {ψ : MFOTL} {f : Formula} {ctx : Ctx} (h : Efc.Pol.front ps ψ = .ok (ctx.sg, f))
    (hh : ∀ d ∈ ps.events, '#' ∉ d.event.toList) {m fs : Bool} {f0 : TyFormula} {lf : LFormula TVar}
    (h1 : typedCopy ctx.sg (firstPass m f) = .ok f0) (h3 : lformulaChecked fs false f0 (ctx.sg.usedNames f0) = .ok lf) : NameSide ctx lf := by
  obtain ⟨evs, φ', hr, hs, -⟩ := Checks.front_facts h
  have hres := sig_free h
  obtain ⟨hk, h4, -, -⟩ := Front.lformulaChecked_eq h3
  obtain ⟨sc, nk⟩ := NoCircle.front_ok hk h4 (NoCircle.policy_apart hr hs h1)
  have hlet : ∀ r ∈ lf.lets, ∀ e, e = "" ∨ e = "_pos" ∨ e = "_neg" → EF.reservedName (r.name ++ e) = false := fun r hr' e he => by
    rcases Checks.front_letsE h3 hr' with ⟨r0, h5, ho⟩ | ⟨a, ha, k, -, h5⟩
    · exact of_free (lets_free hr ((TypeNames.front0_names hs h1).2 r0 h5)) ho he
    · rw [h5]
      simp only [EF.stems, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [not_res, String.toList_append, List.cons_prefix_cons]
  have hne : ∀ e, Rd lf e → IsEv ctx.sg e := fun e he =>
    (front_free (front0_free hs h1) h3 he.1).resolve_right fun ⟨d, hd, e'⟩ => he.2 (List.mem_map.2 ⟨d, hd, e'⟩)
  refine ⟨nk.nodup, fun r hr' e he hm => ?_, fun r hr' => ?_, fun r hr' j hj e => ?_, fun r hr' => Checks.front_noHash hr hs h1 hk h4 r hr', fun e he => ⟨hne e he, fun j hj e' => ?_, ?_, ?_⟩,
    ⟨fun r hr' => ⟨fun h => (nk.parts r hr' _ (.inl rfl)).2 h.1, fun h => (nk.parts r hr' _ (.inr rfl)).2 h.1⟩,
      fun r hr' => ⟨hlet r hr' _ (.inr (.inl rfl)), hlet r hr' _ (.inr (.inr rfl))⟩⟩, sc, nk⟩
  · obtain ⟨s, hs', e'⟩ := List.mem_map.1 hm
    exact (nk.parts r hr' e he).1 s hs' e'
  · have := hlet r hr' "" (.inl rfl); rwa [String.append_empty] at this
  · exact (nk.held j hj "" (by simp)).1 r hr' (by rw [String.append_empty]; exact e)
  · exact (nk.held j hj "" (by simp)).2 (by rw [String.append_empty, ← e']; exact he.1)
  · exact hres e (Checks.isEvent_mem (Checks.isEvent_iff.2 (hne e he)))
  · exact Checks.ev_noHash h hh e (hne e he)

/-! ## The premises of `types_ok` -/

/-- What the typing itself says of the capabilities and the LETs (B4 gives it). -/
structure TypeSide (ctx : Ctx) (lf : LFormula TVar) (K : Caps) (dC dS : String → List DC) : Prop where
  capC : ∀ e, K.C e → (∃ p, ctx.sg.find? e = some (.pred p) ∧ p.enftype.isCausable = true) ∨ e ∈ nms lf.lets
  capS : ∀ e, K.S e → (∃ p, ctx.sg.find? e = some (.pred p) ∧ p.enftype.isSuppressable = true) ∨ e ∈ nms lf.lets
  capE : ∀ e, K.E e → e ∉ nms lf.lets
  one : ∀ r ∈ lf.lets, ¬(K.C r.name ∧ K.S r.name)
  ok : ∀ pre le post, lf.lets = pre ++ le :: post →
    LetOkD K (K.G le.name) (K.C le.name) (K.S le.name) (le.args.map (·.1)) le.body (dC le.name) (dS le.name) ∧ ShB (Allow (Rd lf) pre) le.body

open Classical in
/-- The types: those of the signature for its events, for a LET what its capabilities ask. -/
noncomputable def tyOf (ctx : Ctx) (lf : LFormula TVar) (K : Caps) (e : String) : Enftype :=
  if e ∈ nms lf.lets then if K.C e then Enftype.cau else Enftype.sup
  else match ctx.sg.find? e with | some (.pred p) => p.enftype | _ => Enftype.sup

/-- **The names and the typing give the premises of `types_ok`.** -/
theorem env_of {ctx : Ctx} {lf : LFormula TVar} {K : Caps} {dC dS : String → List DC} (hal : ctx.allowTable = true)
    (hz : ((Float.ofBits 0).toBits == 0) = true) (N : NameSide ctx lf) (T : TypeSide ctx lf K dC dS) :
    Env ctx lf.lets K (tyOf ctx lf K) (Rd lf) dC dS := by
  refine ⟨hal, hz, N.nodup, N.parts, N.notres, N.held, fun e he => ?_, 
    fun r hr h => ?_, fun r hr h => ?_, T.capE, N.hash, fun e he => (N.ev e he).2.2.2, T.ok⟩
  · obtain ⟨⟨p, hp⟩, h1, h2, -⟩ := N.ev e he
    refine ⟨⟨p, hp, by simp only [tyOf, if_neg he.2, hp], fun h => ?_, fun h => ?_⟩, he.2, h1, h2⟩
    · obtain ⟨q, hq, h3⟩ := (T.capC e h).resolve_right he.2
      rw [hp] at hq; cases hq; exact h3
    · obtain ⟨q, hq, h3⟩ := (T.capS e h).resolve_right he.2
      rw [hp] at hq; cases hq; exact h3
  · simp only [tyOf, if_pos (List.mem_map_of_mem (f := (·.name)) hr), if_pos h]
  · simp only [tyOf, if_pos (List.mem_map_of_mem (f := (·.name)) hr), if_neg fun h' => T.one r hr ⟨h', h⟩]
end GuardKeep
