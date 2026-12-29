/-
  **What the clauses of a typed formula are like** (for C10): `Cl G D W cl`: the trigger is a plain one (`Tok`), ready for the
  variables of `D` (`Q`), and the effects use only variables of `W`. `Un cl`: no condition, and only causing.
  Each step of `replay` keeps this.
-/
import Proof.New.Typing.KeepFold
import Proof.New.Typing.AllMain
import Proof.Compiler.FvVars
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf AuxAll AuxRules
namespace GuardKeep
variable [AuxRules.CC]

/-! ## More guards, and other names -/

mutual
theorem v_mono {G G' : String → Prop} (hG : ∀ r, G r → G' r) {x : TVar} : ∀ (f : TF) (p : Bool), V G x p f → V G' x p f
  | .mk f i, p, h => by
    rw [v_mk] at h ⊢
    cases f with
    | pred e ts => simp only [VF] at h ⊢; exact ⟨h.1, hG _ h.2.1, h.2.2⟩
    | pred' _ _ g | label _ g => simp only [VF] at h ⊢; exact v_mono hG g _ h
    | neg g => simp only [VF] at h ⊢; exact v_mono hG g _ h
    | and s fs => cases p <;> simp only [VF, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> first | exact (v_monoL hG fs _).1 h | exact (v_monoL hG fs _).2 h
    | or s fs => cases p <;> simp only [VF, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> first | exact (v_monoL hG fs _).1 h | exact (v_monoL hG fs _).2 h
    | imp s f g => cases p <;> simp only [VF, if_true, if_false, Bool.false_eq_true] at h ⊢ <;>
        first | exact ⟨v_mono hG f _ h.1, v_mono hG g _ h.2⟩ | exact h.imp (v_mono hG f _) (v_mono hG g _)
    | _ => simpa only [VF] using h
theorem v_monoL {G G' : String → Prop} (hG : ∀ r, G r → G' r) {x : TVar} : ∀ (fs : List TF) (p : Bool),
    (VAll G x p fs → VAll G' x p fs) ∧ (VEx G x p fs → VEx G' x p fs)
  | [], p => by simp [VAll, VEx]
  | f :: fs, p => by
    simp only [VAll, VEx]
    exact ⟨fun h => ⟨v_mono hG f _ h.1, (v_monoL hG fs p).1 h.2⟩, fun h => h.imp (v_mono hG f _) (v_monoL hG fs p).2⟩
end

theorem q_mono {G G' : String → Prop} (hG : ∀ r, G r → G' r) {y p t} (h : Q G y p t) : Q G' y p t :=
  h.imp (v_mono hG _ _) fun h => ⟨h.1, h.2.imp (fun h κ hκ => let ⟨g, hg, h⟩ := h κ hκ; ⟨g, hg, v_mono hG _ _ h.1, h.2⟩) id⟩

section
variable {rn : Bool → String → String}
mutual
theorem v_ren {G : String → Prop} (hG : ∀ pol r, G r → G (rn pol r)) {x : TVar} : ∀ (f : TF) (p pol : Bool), V G x p f → V G x p (mapPredicate rn pol f)
  | .mk f i, p, pol, h => by
    rw [v_mk] at h
    unfold mapPredicate
    rw [v_mk]
    cases f with
    | pred e ts => simp only [VF] at h ⊢; exact ⟨h.1, hG _ _ h.2.1, h.2.2⟩
    | pred' _ _ g | label _ g => simp only [VF] at h ⊢; exact v_ren hG g _ _ h
    | neg g => simp only [VF] at h ⊢; exact v_ren hG g _ _ h
    | and s fs => cases p <;> simp only [VF, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> first | exact (v_renL hG fs _ _).1 h | exact (v_renL hG fs _ _).2 h
    | or s fs => cases p <;> simp only [VF, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> first | exact (v_renL hG fs _ _).1 h | exact (v_renL hG fs _ _).2 h
    | imp s f g => cases p <;> simp only [VF, if_true, if_false, Bool.false_eq_true] at h ⊢ <;>
        first | exact ⟨v_ren hG f _ _ h.1, v_ren hG g _ _ h.2⟩ | exact h.imp (v_ren hG f _ _) (v_ren hG g _ _)
    | _ => simp only [VF] at h ⊢ <;> exact h
theorem v_renL {G : String → Prop} (hG : ∀ pol r, G r → G (rn pol r)) {x : TVar} : ∀ (fs : List TF) (p pol : Bool),
    (VAll G x p fs → VAll G x p (mapPredicateList rn pol fs)) ∧ (VEx G x p fs → VEx G x p (mapPredicateList rn pol fs))
  | [], p, pol => by simp [VAll, VEx, mapPredicateList]
  | f :: fs, p, pol => by
    simp only [VAll, VEx, mapPredicateList]
    exact ⟨fun h => ⟨v_ren hG f _ _ h.1, (v_renL hG fs p pol).1 h.2⟩, fun h => h.imp (v_ren hG f _ _) (v_renL hG fs p pol).2⟩
end

theorem ren_ne {pol} : ∀ {fs : List TF}, fs ≠ [] → mapPredicateList rn pol fs ≠ []
  | [], h => absurd rfl h
  | _ :: _, _ => by simp [mapPredicateList]
mutual
theorem n_ren : ∀ (f : TF) (p pol : Bool), N p f → N p (mapPredicate rn pol f)
  | .mk f i, p, pol, h => by
    rw [n_mk] at h
    unfold mapPredicate
    rw [n_mk]
    cases f with
    | neg g => simp only [NF] at h ⊢; exact n_ren g _ _ h
    | label _ g | prev _ g | next _ g | once _ g | eventually _ g | historically _ g | always _ g => simp only [NF] at h ⊢; exact n_ren g _ _ h
    | and s fs | or s fs => simp only [NF] at h ⊢; exact ⟨fun hp => ren_ne (h.1 hp), n_renL fs _ _ h.2⟩
    | imp s f g | since _ _ f g | «until» _ _ f g => simp only [NF] at h ⊢; exact ⟨n_ren f _ _ h.1, n_ren g _ _ h.2⟩
    | _ => simp only [NF] at h ⊢ <;> exact h
theorem n_renL : ∀ (fs : List TF) (p pol : Bool), NL p fs → NL p (mapPredicateList rn pol fs)
  | [], p, pol, _ => by simp [NL, mapPredicateList]
  | f :: fs, p, pol, h => by
    simp only [NL, mapPredicateList] at h ⊢
    exact ⟨n_ren f _ _ h.1, n_renL fs _ _ h.2⟩
end
theorem leaf_ren {pol} {f : TF} (h : Leaf f) : Leaf (mapPredicate rn pol f) := by
  cases f with | mk f i => ?_
  cases f <;> simp_all [Leaf, LeafF, F.form, mapPredicate]
theorem e_ren {pol y} {f : TF} (h : Leaf f) : E y (mapPredicate rn pol f) ↔ E y f := by
  cases f with | mk f i => ?_
  unfold E mapPredicate
  rw [v_mk, v_mk]
  cases f <;> simp_all [Leaf, LeafF, F.form, VF]
end

/-! ## Clauses -/

/-- The variables of an effect. -/
def evv : Effect → List TVar
  | .cau _ ts | .sup _ ts | .evCau _ _ ts _ | .evSup _ _ ts _ | .nextCau _ _ ts | .nextSup _ _ ts => Efc.Term.fvList ts
  | .nextTT _ => []

structure Cl (G : String → Prop) (D W : TVar → Prop) (cl : Clause) : Prop where
  tok : Tok true cl.trigger
  q : ∀ y, D y → Q G y true cl.trigger
  ev : ∀ e ∈ cl.effects, evS e = false ∧ ∀ v ∈ evv e, W v

def Un (cl : Clause) : Prop := triv cl = true ∧ cl.effects ≠ [] ∧ ∀ e ∈ cl.effects, ∃ r ts, e = .cau r ts

/-- The clauses of a formula: each is as one of the pairs `D i`, `W i` says. `u`: without condition, and there is one. -/
def InvC (G : String → Prop) (u : Bool) (D W : Nat → TVar → Prop) (cs : List Clause) : Prop :=
  (∀ cl ∈ cs, ∃ i, Cl G (D i) (W i) cl) ∧ (u = true → cs ≠ [] ∧ ∀ cl ∈ cs, Un cl)

def fvOne : Effect → Except String (List TVar)
  | .cau _ ts | .sup _ ts | .evCau _ _ ts _ | .nextCau _ _ ts | .nextSup _ _ ts => pure (Efc.Term.fvList ts)
  | .nextTT _ => pure []
  | .evSup .. => throw "Match_failure: Effect.to_typed"

theorem fvs_of {W : TVar → Prop} {es : List Effect} (h : ∀ e ∈ es, evS e = false ∧ ∀ v ∈ evv e, W v) :
    ∃ vs, Effect.fvs es = .ok vs ∧ ∀ v ∈ vs, W v := by
  obtain ⟨vs, hv⟩ : ∃ vs, es.mapM fvOne = .ok vs :=
    mapM_ok fun e he => by
      have := (h e he).1
      cases e <;> first | exact ⟨_, rfl⟩ | simp [evS] at this
  refine ⟨setOfList vs.flatten, ?_, fun v hm => ?_⟩
  · unfold Effect.fvs; exact congrArg (fun x : Except String (List (List TVar)) => x >>= fun vs => pure (setOfList vs.flatten)) hv
  · obtain ⟨l, hl, hm⟩ := List.mem_flatten.1 (EnfflashVerified.setOfList_sub hm)
    obtain ⟨e, he, h1⟩ := exM_mem hv l hl
    have h2 := (h e he).2
    cases e <;> first | (cases h1; exact h2 v (by simpa [evv] using hm)) | cases h1

/-- `replay` gives the clauses with the names of the switches. -/
theorem inv_ren {G u D W cs} (hG : ∀ pol r, G r → G (fixPredicateNames m pol r)) (h : InvC G u D W cs) : InvC G u D W (fixC m cs) := by
  have e : fixC m cs = cs.map (EnfflashVerified.renCl m) := EnfflashVerified.fixSols_one m cs _ _
  rw [e]
  refine ⟨fun cl hc => ?_, fun hu => ?_⟩
  · obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨ix, h⟩ := h.1 c hc0
    have back : ∀ κ ∈ (EnfflashVerified.renCl m c).trigger.guards, ∃ κ0 ∈ c.trigger.guards, κ = κ0.map (mapPredicate (fixPredicateNames m) false) := by
      intro κ hκ; obtain ⟨κ0, h0, rfl⟩ := List.mem_map.1 hκ; exact ⟨κ0, h0, rfl⟩
    refine ⟨ix, ⟨n_ren _ _ _ h.tok.n, fun κ hκ g hg => ?_⟩, fun y hy => ?_, fun e he => ?_⟩
    · obtain ⟨κ0, h0, rfl⟩ := back κ hκ
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      exact leaf_ren (h.tok.leaf κ0 h0 g0 hg0)
    · refine (h.q y hy).imp (v_ren hG _ _ _) fun hg => ⟨fun h0 => hg.1 (List.map_eq_nil_iff.1 h0), hg.2.imp (fun hg κ hκ => ?_) fun hg κ hκ => ?_⟩
      · obtain ⟨κ0, h0, rfl⟩ := back κ hκ
        obtain ⟨g, hg, hp⟩ := hg κ0 h0
        exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, v_ren hG _ _ _ hp.1, fun he => hp.2 ((e_ren (h.tok.leaf κ0 h0 g hg)).1 he)⟩
      · obtain ⟨κ0, h0, rfl⟩ := back κ hκ
        obtain ⟨g, hg, hp⟩ := hg κ0 h0
        exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, (e_ren (h.tok.leaf κ0 h0 g hg)).2 hp⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      have := h.ev e0 he0
      cases e0 <;> simpa [Effect.mapPredicate, evS, evv] using this
  · obtain ⟨h1, h2⟩ := h.2 hu
    refine ⟨fun h0 => h1 (List.map_eq_nil_iff.1 h0), fun cl hc => ?_⟩
    obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨a, b, d⟩ := h2 c hc0
    refine ⟨?_, fun h0 => b (List.map_eq_nil_iff.1 h0), fun e he => ?_⟩
    · obtain ⟨⟨gs, ⟨fl, i⟩⟩, es, ls⟩ := c
      simp only [triv, Bool.and_eq_true, List.isEmpty_iff, F.form] at a
      obtain ⟨rfl, a⟩ := a
      cases fl <;> simp_all [triv, EnfflashVerified.renCl, mapPredicate, F.form]
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      obtain ⟨r, ts, rfl⟩ := d e0 he0
      exact ⟨_, _, rfl⟩

/-- Conditions joined to the filters. -/
theorem inv_filter {G u D D' W cs} {l : List TF} (h : InvC G u D W cs) (hn : ∀ o ∈ l, N true o)
    (hD : ∀ i y, D' i y → D i y ∨ ∃ o ∈ l, V G y true o) : InvC G false D' W (filterCls (fun flt => andN (flt :: l)) cs) := by
  refine ⟨fun cl hc => ?_, fun h => absurd h (by decide)⟩
  obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hc
  obtain ⟨ix, h⟩ := h.1 c hc0
  refine ⟨ix, ⟨acN _ _ (n_mk.2 ?_), h.tok.leaf⟩, fun y hy => ?_, h.ev⟩
  · simp only [NF, nl_iff]
    exact ⟨fun h => absurd h (by decide), fun o ho => (List.mem_cons.1 ho).elim (fun e => e ▸ h.tok.n) (hn o)⟩
  · rcases hD ix y hy with hy | ⟨o, ho, hv⟩
    · exact (h.q y hy).imp_left fun hv => ac _ _ (and_t.2 ⟨_, .head _, hv⟩)
    · exact .inl (ac _ _ (and_t.2 ⟨o, .tail _ ho, hv⟩))

theorem optM_ok {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) → ∃ bs, l.mapM f = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (.head _)
    obtain ⟨bs, hs⟩ := optM_ok (l := l) fun x hx => h x (.tail _ hx)
    exact ⟨b :: bs, by rw [List.mapM_cons, hb, hs]; rfl⟩
theorem optM_ne {α β : Type} {f : α → Option β} {l : List α} {l'} (hn : l ≠ []) (h : l.mapM f = some l') : l' ≠ [] := by
  cases l with
  | nil => exact absurd rfl hn
  | cons a l =>
    rw [List.mapM_cons] at h
    cases h1 : f a with
    | none => rw [h1] at h; cases h
    | some x => cases h2 : l.mapM f with
      | none => rw [h1, h2] at h; cases h
      | some xs => rw [h1, h2] at h; cases h; simp
theorem exM_ne {α β : Type} {f : α → Except String β} {l : List α} {l'} (hn : l ≠ []) (h : l.mapM f = .ok l') : l' ≠ [] := by
  cases l with
  | nil => exact absurd rfl hn
  | cons a l =>
    rw [List.mapM_cons] at h
    cases h1 : f a with
    | error => rw [h1] at h; cases h
    | ok x => cases h2 : l.mapM f with
      | error => rw [h1, h2] at h; cases h
      | ok xs => rw [h1, h2] at h; cases h; simp

theorem tok_tt {gs : List (List TF)} {i} (h : gs = []) : Tok true ⟨gs, .mk .TT i⟩ := ⟨n_mk.2 (by simp only [NF]), by rw [h]; exact fun _ h => nomatch h⟩

/-- **EVENTUALLY defers clauses without condition.** -/
theorem inv_ev {G D W cs i j} (held : Option Held) (h : InvC G true D W cs) :
    ∃ cls, evPart i j held false cs = some cls ∧ InvC G false (fun _ _ => False) W cls := by
  obtain ⟨hne, hu⟩ := h.2 rfl
  have one : ∀ cl ∈ cs, ∃ c', evOne j held false cl = some c' ∧ (∃ ix, Cl G (fun _ => False) (W ix) c') ∧ c'.effects ≠ [] := by
    intro cl hc
    obtain ⟨h1, h2, h3⟩ := hu cl hc
    obtain ⟨ix, hh⟩ := h.1 cl hc
    have hs : cl.effects.all Effect.isSimple = true := List.all_eq_true.2 fun e he => by obtain ⟨r, ts, rfl⟩ := h3 e he; rfl
    obtain ⟨es, he⟩ := simple_ev (j := j) (held := held) hs
    refine ⟨{ cl with effects := es }, ?_, ⟨ix, hh.tok, fun _ h => h.elim, fun e hm => ?_⟩, exM_ne h2 he⟩
    · unfold evOne; rw [h1, show evQ false cl.effects = true from hs]; simp only [Bool.and_self, if_true, he]
    · obtain ⟨e0, h0, e1⟩ := exM_mem he e hm
      have hw := hh.ev e0 h0
      obtain ⟨r, ts, rfl⟩ := h3 e0 h0
      cases e1; exact ⟨rfl, hw.2⟩
  obtain ⟨cls, hs⟩ := optM_ok fun cl hc => (one cl hc).imp fun _ h => h.1
  have hall : ∀ c ∈ cls, (∃ ix, Cl G (fun _ => False) (W ix) c) ∧ c.effects ≠ [] := by
    intro c hc
    obtain ⟨cl, hcl, e⟩ := optM_mem hs c hc
    obtain ⟨c', e', h⟩ := one cl hcl
    rw [e] at e'; cases e'; exact h
  refine ⟨cls, ?_, fun c hc => (hall c hc).1, fun h => absurd h (by decide)⟩
  unfold evPart
  rw [evCls_one, hs]
  simp only [Option.bind_some]
  rw [if_pos]
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (optM_ne hne hs)
  rw [Bool.or_eq_true]
  refine .inr (List.any_eq_true.2 ⟨c, hc, ?_⟩)
  have := (hall c hc).2
  cases he : c.effects <;> simp_all

/-- **NEXT too.** -/
theorem inv_next {G D W cs is} (h : InvC G true D W cs) :
    ∃ cls, nextCls is cs = some cls ∧ cls.isEmpty = false ∧ InvC G false (fun _ _ => False) W cls := by
  obtain ⟨hne, hu⟩ := h.2 rfl
  have one : ∀ cl ∈ cs, ∃ c', nextC is cl = .ok (some c') ∧ ∃ ix, Cl G (fun _ => False) (W ix) c' := by
    intro cl hc
    obtain ⟨h1, h2, h3⟩ := hu cl hc
    obtain ⟨ix, hh⟩ := h.1 cl hc
    have hs : cl.effects.all Effect.isSimple = true := List.all_eq_true.2 fun e he => by obtain ⟨r, ts, rfl⟩ := h3 e he; rfl
    obtain ⟨es, he⟩ : ∃ es, cl.effects.mapM (Effect.nextize is) = .ok es := mapM_ok fun e he => by
      obtain ⟨r, ts, rfl⟩ := h3 e he; exact ⟨_, rfl⟩
    refine ⟨{ trigger := Trigger.make (mkF .TT), effects := es, labels := cl.labels }, ?_, ⟨ix, tok_tt rfl, fun _ h => h.elim, fun e hm => ?_⟩⟩
    · unfold nextC
      rw [if_pos]
      · rw [he]; rfl
      · have h4 : cl.effects.isEmpty = false := by cases hh : cl.effects <;> simp_all
        simp only [triv, Bool.and_eq_true] at h1
        unfold nextB
        simp only [hs, h4, Bool.and_false, Bool.not_false, Bool.and_true]
        have h5 := h1.2
        split at h5
        · first | rfl | (rename_i e; rw [e])
        · cases h5
    · obtain ⟨e0, h0, e1⟩ := exM_mem he e hm
      have hw := hh.ev e0 h0
      obtain ⟨r, ts, rfl⟩ := h3 e0 h0
      cases e1; exact ⟨rfl, hw.2⟩
  obtain ⟨os, hos⟩ := mapM_ok (l := cs) (f := nextC is) fun cl hc => (one cl hc).elim fun _ h => ⟨_, h.1⟩
  have hsome : ∀ o ∈ os, ∃ c, o = some c ∧ ∃ ix, Cl G (fun _ => False) (W ix) c := by
    intro o ho
    obtain ⟨cl, hcl, e⟩ := exM_mem hos o ho
    obtain ⟨c', e', h⟩ := one cl hcl
    rw [e] at e'; cases e'; exact ⟨c', rfl, h⟩
  have hn : nextCls is cs = optAll os := by
    have e : nextClauses is true [(cs, .TT, .leaf)] = .ok ([(cs, Constr.TT, Deriv.leaf)].filterMap fun s => (optAll os).map (·, s.2)) :=
      filterMapM_pure fun a ha => by
        obtain rfl := List.mem_singleton.1 ha
        show (cs.mapM (nextC is) >>= _) = _
        rw [hos]; rfl
    unfold nextCls
    rw [e]
    cases optAll os <;> rfl
  obtain ⟨cls, hc⟩ : ∃ cls, optAll os = some cls := optM_ok (f := id) fun o ho => (hsome o ho).imp fun _ h => h.1
  refine ⟨cls, hn.trans hc, ?_, fun c hm => ?_, fun h => absurd h (by decide)⟩
  · have := optM_ne (f := id) (exM_ne hne hos) hc
    cases cls <;> simp_all
  · obtain ⟨o, ho, e⟩ := optM_mem (f := id) hc c hm
    obtain ⟨c', rfl, h⟩ := hsome o ho
    cases e; exact h

theorem pull_le {ctx : Ctx} {m x p t t'} (h : Tok p t) (e : pullGuardC ctx m x p t = some t') : Le p t t' := by
  have fin : ∀ {t1}, Le p t t1 → Le p t t1.dedup := fun h => ⟨dedup_tok h.1, fun G y hq => (h.2 G y hq).imp id dedup_gd⟩
  have self : Le p t t := ⟨h, fun _ _ h => h⟩
  unfold pullGuardC at e
  dsimp only at e
  cases h0 : tryPullingGuard m x p t false with
  | some t2 => rw [h0] at e; cases e; exact fin (try_le h h0)
  | none =>
    rw [h0] at e; dsimp only at e
    cases h1 : (if ctx.allowTable = true then tryPullingGuard m x p t true else none) with
    | some t2 =>
      rw [h1] at e; cases e
      split at h1
      · exact fin (try_le h h1)
      · cases h1
    | none =>
      rw [h1] at e; dsimp only at e
      split at e
      · cases e; exact fin self
      · cases e
theorem step_le {ctx : Ctx} {m x p t t'} (h : Tok p t) (e : quantStepC ctx m p x (some t) = some t') : Le p t t' := by
  unfold quantStepC at e
  simp only [Option.bind_some] at e
  split at e
  · cases e
  · exact pull_le h e

/-- **EXISTS, suppressed**: all clauses get their guards. `h21`: `p21` of Trig.lean. -/
theorem inv_quant {ctx : Ctx} {m x G u D W cs} (h21 : quantStep ctx m true = quantStepC ctx m true)
    (hG : ∀ r, G r → Gq m ctx.allowTable r) (h : InvC G u D W cs) (hW : ∀ i y, W i y → D i y) :
    ∃ cls, quantCls ctx m true x cs = some cls ∧ InvC G false D W cls := by
  have one : ∀ cl ∈ cs, ∃ c', (match Effect.fvs cl.effects with
      | .ok vars => (vars.foldr (quantStep ctx m true) (some cl.trigger)).map fun t => { cl with trigger := guardOwn ctx m true x t }
      | .error _ => none) = some c' ∧ ∃ ix, Cl G (D ix) (W ix) c' := by
    intro cl hc
    obtain ⟨ix, hh⟩ := h.1 cl hc
    obtain ⟨vs, hv, hw⟩ := fvs_of hh.ev
    obtain ⟨t, ht, hl⟩ := fold_ready (ctx := ctx) (m := m) hh.tok vs fun y hy => q_mono hG (hh.q y (hW ix y (hw y hy)))
    rw [hv]; dsimp only
    rw [h21, ht]
    have h2 : Le true t (guardOwn ctx m true x t) := by
      unfold guardOwn
      rw [h21]
      split
      · cases e : quantStepC ctx m true x (some t) with
        | none => exact ⟨hl.1, fun _ _ h => h⟩
        | some t' => exact step_le hl.1 e
      · exact ⟨hl.1, fun _ _ h => h⟩
    exact ⟨_, rfl, ix, h2.1, fun y hy => h2.2 G y (hl.2 G y (hh.q y hy)), hh.ev⟩
  obtain ⟨cls, hs⟩ := optM_ok fun cl hc => (one cl hc).imp fun _ h => h.1
  refine ⟨cls, hs, fun c hc => ?_, fun h => absurd h (by decide)⟩
  obtain ⟨cl, hcl, e⟩ := optM_mem hs c hc
  obtain ⟨c', e', h⟩ := one cl hcl
  rw [e] at e'; cases e'; exact h
end GuardKeep
