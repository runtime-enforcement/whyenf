/-
  **D2: `compileLets` gives a result** for the answer of the constraint that D1 finds: each LET that the constraint speaks of has exactly the type `v e`,
  and one of its own solutions has all its bounds in the constraint, so `findLetClauses` finds one.
  `ccD M v`: this as the condition on constraints for `aux` (`M`: the final map of the LETs); below it, what is needed to show it for events and LETs.
-/
import Proof.New.Typing.Solve2
set_option linter.unusedVariables false
open Efc Efc.Enf
namespace Sat

/-- One of the solutions `w` of a LET has only bounds of `L`. -/
def OneIn (v : String → Enftype) (w : Sols) (L : List Lv) : Prop :=
  ∃ sols s, w = .possible sols ∧ s ∈ sols ∧ Plain s.2.1 ∧ Sat v s.2.1 ∧ ∀ x ∈ lv s.2.1, x ∈ L

/-- Each LET that `L` speaks of (but those in `X`) has both bounds `v e` there, `cau` or `sup`, and a solution for it with only bounds of `L`. -/
def Cov (M : LetMap) (v : String → Enftype) (X : String → Prop) (L : List Lv) : Prop :=
  ∀ e d, ¬ X e → M.find e = some d → e ∈ L.map (·.1) → (e, true, v e) ∈ L ∧ (e, false, v e) ∈ L ∧
    ((v e = Enftype.cau ∧ OneIn v d.cauSols L) ∨ (v e = Enftype.sup ∧ OneIn v d.supSols L))

theorem OneIn.mono {v w L L'} (h : OneIn v w L) (hs : ∀ x ∈ L, x ∈ L') : OneIn v w L' := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h; exact ⟨a, b, h1, h2, h3, h4, fun x hx => hs x (h5 x hx)⟩

theorem cov_union {M v X} {Ls : List (List Lv)} {L : List Lv} (hL : ∀ x, x ∈ L ↔ ∃ l ∈ Ls, x ∈ l) (h : ∀ l ∈ Ls, Cov M v X l) : Cov M v X L := by
  intro e d hx hd he
  obtain ⟨x, hx1, rfl⟩ := List.mem_map.1 he
  obtain ⟨l, hl, hx2⟩ := (hL x).1 hx1
  have hs : ∀ y ∈ l, y ∈ L := fun y hy => (hL y).2 ⟨l, hl, hy⟩
  obtain ⟨h1, h2, h3⟩ := h l hl _ d hx hd (List.mem_map_of_mem hx2)
  exact ⟨hs _ h1, hs _ h2, h3.imp (fun h => ⟨h.1, h.2.mono hs⟩) fun h => ⟨h.1, h.2.mono hs⟩⟩

def Has (M : LetMap) (v : String → Enftype) (X : String → Prop) (c : Constr) : Prop := Sat v c ∧ Plain c ∧ Cov M v X (lv c)

theorem has_conj {M v X cs} (h : ∀ c ∈ cs, Has M v X c) : Has M v X (.conj cs) := by
  refine ⟨by simp only [Sat]; exact all_iff.2 fun c hc => (h c hc).1, by simp only [Plain]; exact plainL_iff.2 fun c hc => (h c hc).2.1, ?_⟩
  refine cov_union (Ls := cs.map lv) (fun x => ?_) fun l hl => ?_
  · rw [lv, mem_lvL]; simp
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl; exact (h c hc).2.2

/-- The condition on constraints for `aux`. -/
def ccD (M : LetMap) (v : String → Enftype) : AuxRules.CC where
  C := Has M v fun _ => False
  tt := ⟨by simp only [Sat], by simp only [Plain], fun e d _ _ he => by simp [lv] at he⟩
  conj := has_conj

theorem has_simp (hb : EtEq) {M v X c} (h : Has M v X c) : Has M v X (Constr.acSimplify c) := by
  have hl := simp_lv hb c h.2.1 h.1
  refine ⟨simp_sat hb c h.1, simp_plain c h.2.1, ?_⟩
  exact cov_union (Ls := [lv c]) (fun x => by rw [hl]; simp) (by simpa using h.2.2)

theorem Has.weak {M v X Y c} (h : Has M v X c) (hx : ∀ e, X e → Y e) : Has M v Y c :=
  ⟨h.1, h.2.1, fun e d hn => h.2.2 e d fun h => hn (hx e h)⟩

/-- A bound on a name that is no LET (an event, or a tag). -/
theorem has_geq {M : LetMap} {v X e t} (hm : ¬ X e → M.find e = none) (h : Ge (v e) t) : Has M v X (.geq e t) :=
  ⟨by simp only [Sat]; exact h, by simp only [Plain], fun e' d hx hd he => by
    simp only [lv, List.map_cons, List.map_nil, List.mem_singleton] at he; subst he; rw [hm hx] at hd; cases hd⟩
theorem has_leq {M : LetMap} {v X e t} (hm : ¬ X e → M.find e = none) (h : Ge t (v e)) : Has M v X (.leq e t) :=
  ⟨by simp only [Sat]; exact h, by simp only [Plain], fun e' d hx hd he => by
    simp only [lv, List.map_cons, List.map_nil, List.mem_singleton] at he; subst he; rw [hm hx] at hd; cases hd⟩

/-! ## The LETs -/

/-- What a solution of the LET `e` with the type `t` has, before its tag. -/
def Pre (M : LetMap) (v : String → Enftype) (e : String) (t : Enftype) (c : Constr) : Prop :=
  Has M v (· = e) c ∧ (e, true, t) ∈ lv c ∧ (e, false, t) ∈ lv c

/-- What `typeLetAuxSols` puts on a solution of the body. -/
theorem pre_set (hb : EtEq) {M v e t c} (hv : v e = t) (h : Has M v (fun _ => False) c) :
    Pre M v e t (Constr.acSimplify (.conj [c, .geq e t, .leq e t])) := by
  have h0 : Has M v (· = e) (.conj [c, .geq e t, .leq e t]) := has_conj fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h.weak fun _ h => h.elim
    · exact has_geq (fun h => absurd rfl h) (hv ▸ ge_self _)
    · exact has_leq (fun h => absurd rfl h) (hv ▸ ge_self _)
  have hl := simp_lv hb _ h0.2.1 h0.1
  exact ⟨has_simp hb h0, (hl _).2 (by simp [lv, lvL]), (hl _).2 (by simp [lv, lvL])⟩

/-- Two solutions together (`SINCE` suppressed). -/
theorem pre_conj {M v e t} {c c' : Constr} (h : Pre M v e t c) (h' : Pre M v e t c') : Pre M v e t (.conj [c, c']) := by
  have h2 := h.2
  refine ⟨has_conj fun x hx => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h.1
    · exact h'.1
  · rw [lv, lvL]; exact List.mem_append_left _ h2.1
  · rw [lv, lvL]; exact List.mem_append_left _ h2.2

theorem pre_simp (hb : EtEq) {M v e t c} (h : Pre M v e t c) : Pre M v e t (Constr.acSimplify c) :=
  have hl := simp_lv hb _ h.1.2.1 h.1.1
  ⟨has_simp hb h.1, (hl _).2 h.2.1, (hl _).2 h.2.2⟩

/-- With its tag, the solution counts for `ccD`: `tagOptions nm sols` are the solutions of the LET `e` in the final map. -/
theorem tagged (hb : EtEq) {M : LetMap} {v : String → Enftype} {e t nm} {D : LetD} {sols : List Sol} {cs c d} (hD : M.find e = some D) (hv : v e = t)
    (ht : (t = Enftype.cau ∧ D.cauSols = .possible (tagOptions nm sols)) ∨ (t = Enftype.sup ∧ D.supSols = .possible (tagOptions nm sols)))
    (hn : ∀ i : Nat, M.find s!"{nm}{i}" = none ∧ Ge (v s!"{nm}{i}") Enftype.obs) (hs : (cs, c, d) ∈ sols) (h : Pre M v e t c) :
    ∃ c', (cs, c', d) ∈ tagOptions nm sols ∧ (ccD M v).C c' := by
  have key : ∀ c', (cs, c', d) ∈ tagOptions nm sols → Pre M v e t c' → (ccD M v).C c' := by
    intro c' hm h'
    refine ⟨h'.1.1, h'.1.2.1, fun e' d' _ hd he => ?_⟩
    by_cases q : e' = e
    · subst q
      rw [hD] at hd; cases hd
      have o : OneIn v (.possible (tagOptions nm sols)) (lv c') := ⟨_, _, rfl, hm, h'.1.2.1, h'.1.1, fun _ h => h⟩
      rw [hv]
      refine ⟨h'.2.1, h'.2.2, ?_⟩
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by rw [h2]; exact o⟩
      · exact .inr ⟨h1, by rw [h2]; exact o⟩
    · exact h'.1.2.2 e' d' q hd he
  suffices ∃ c', (cs, c', d) ∈ tagOptions nm sols ∧ Pre M v e t c' by obtain ⟨c', h1, h2⟩ := this; exact ⟨c', h1, key c' h1 h2⟩
  unfold tagOptions
  split
  · cases hs
  · exact ⟨c, hs, h⟩
  · obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.1 hs
    have h0 : Has M v (· = e) (.conj [c, .geq s!"{nm}{i}" Enftype.obs]) := has_conj fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h.1
      · exact has_geq (fun _ => (hn i).1) (hn i).2
    have hl := simp_lv hb _ h0.2.1 h0.1
    refine ⟨Constr.acSimplify (.conj [c, .geq s!"{nm}{i}" Enftype.obs]), List.mem_map.2 ⟨((cs, c, d), i), ?_, rfl⟩, has_simp hb h0,
      (hl _).2 (by rw [lv, lvL]; exact List.mem_append_left _ h.2.1), (hl _).2 (by rw [lv, lvL]; exact List.mem_append_left _ h.2.2)⟩
    exact List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp [eq]⟩

/-! ## The events -/

theorem has_ev {M : LetMap} {v e et t} (hm : M.find e = none) (h : Sat v (AuxRules.evC e et t)) : (ccD M v).C (AuxRules.evC e et t) := by
  simp only [AuxRules.evC, Sat, All, and_true] at h
  exact has_conj fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact has_leq (fun _ => hm) h.1
    · exact has_geq (fun _ => hm) h.2

/-! ## `compileLets` -/

theorem find_let (hb : EtEq) {M : LetMap} {v : String → Enftype} {m : BMap} {L} {e : String} {D : LetD} {cau : Bool} (h : Ans m L) (hf : Fits v m)
    (hD : M.find e = some D) (ho : OneIn v (if cau then D.cauSols else D.supSols) L) : ∃ r, findLetClauses M m e cau = some r := by
  unfold findLetClauses
  rw [hD]
  dsimp only
  split
  · obtain ⟨sols, s, h1, h2, h3, h4, h5⟩ := ho
    rw [h1]
    dsimp only
    obtain ⟨m', h6, -⟩ := solve_one hb h4 h3
    have h7 : Ans m' (lv (Constr.acSimplify s.2.1)) := solve_ans hb _ (simp_plain _ h3) m' (by rw [h6]; exact .head _)
    have h8 : entails m m' = true := entails_ans hb h h7 hf fun x hx => h5 x ((simp_lv hb _ h3 h4 x).1 hx)
    cases e : sols.find? fun (s : Sol) => (Constr.solve (Constr.acSimplify s.2.1)).any (entails m) with
    | none => exact absurd (List.find?_eq_none.1 e s h2) (by rw [h6]; simp [h8])
    | some s' => exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem find_none {M : LetMap} {m : BMap} {e : String} {cau : Bool} (h : m.find e = none) : ∃ r, findLetClauses M m e cau = some r := by
  unfold findLetClauses
  cases M.find e with
  | none => exact ⟨_, rfl⟩
  | some D => dsimp only; rw [h]; exact ⟨_, rfl⟩

theorem mapM_some {α β : Type} {f : α → Except String (Option β)} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok (some b)) →
    ∃ bs, l.mapM f = .ok bs ∧ ∃ cs, bs.mapM id = some cs
  | [], _ => ⟨[], rfl, [], rfl⟩
  | a :: l, h => by
    obtain ⟨b, h1⟩ := h a (.head _)
    obtain ⟨bs, h2, cs, h3⟩ := mapM_some (l := l) fun x hx => h x (.tail _ hx)
    exact ⟨some b :: bs, by rw [List.mapM_cons, h1, h2]; rfl, b :: cs, by rw [List.mapM_cons, h3]; rfl⟩

theorem exists_ok {β : Type} {x : Option β} (h : ∃ b, x = some b) : ∃ b, (Except.ok x : Except String (Option β)) = .ok (some b) :=
  h.elim fun b e => ⟨b, congrArg _ e⟩

/-- **D2.** For the answer `m` of a constraint as `ccD` wants it, `compileLets` gives clauses for every LET.
    `hN`: the map has each LET under its name. -/
theorem compile_ok (hb : EtEq) {M : LetMap} {v : String → Enftype} {c : Constr} {m : BMap} (rec : List (String × LetRecipe))
    (hN : ∀ p ∈ M, p.2.name = p.1) (h : (ccD M v).C c) (hm : Constr.solve (Constr.acSimplify c) = [m]) (hf : Fits v m) :
    ∃ out, compileLets M m rec = .ok (some out) := by
  obtain ⟨h1, h2, h3⟩ := has_simp hb h
  have ha : Ans m (lv (Constr.acSimplify c)) := solve_ans hb _ h2 m (by rw [hm]; exact .head _)
  generalize lv (Constr.acSimplify c) = L at ha h3
  have key : ∀ F : String × LetD → Except String (Option (String × TLet)), (∀ p ∈ M, ∃ b, F p = .ok (some b)) →
      ∃ out, (M.mapM F >>= fun o => pure (o.mapM id)) = (.ok (some out) : Except String (Option (AMap TLet))) := by
    intro F hF
    obtain ⟨bs, h4, cs, h5⟩ := mapM_some hF
    exact ⟨cs, by rw [h4]; exact congrArg Except.ok h5⟩
  unfold compileLets
  refine key _ ?_
  rintro ⟨k, le⟩ hp
  obtain ⟨D, hD⟩ : ∃ D, M.find le.name = some D := by
    rw [hN _ hp]
    unfold AMap.find
    cases e : List.find? (·.1 == k) M with
    | none => exact absurd (List.find?_eq_none.1 e _ hp) (by simp)
    | some q => exact ⟨_, rfl⟩
  dsimp only
  have none_ok : ∀ cau, m.find le.name = none → ∃ r, findLetClauses M m le.name cau = some r := fun cau h => find_none h
  cases e : m.find le.name with
  | none =>
    obtain ⟨r1, e1⟩ := none_ok true e
    obtain ⟨r2, e2⟩ := none_ok false e
    dsimp only
    rw [e1, e2]
    cases le.enftype with
    | none => exact ⟨_, rfl⟩
    | some t =>
      refine exists_ok ?_
      dsimp only
      cases a : t.isCausable <;> cases b : t.isSuppressable <;> exact ⟨_, rfl⟩
  | some b =>
    have hk : le.name ∈ L.map (·.1) := (ha.names _).1 (List.mem_map.2 ⟨_, find_mem e, rfl⟩)
    obtain ⟨g1, g2, g3⟩ := h3 _ D (fun h => h) hD hk
    have eb := ans_let ha hf rfl g1 g2 e
    rw [eb]
    rcases g3 with ⟨g3, g4⟩ | ⟨g3, g4⟩
    · obtain ⟨r, e1⟩ := find_let (cau := true) hb ha hf hD g4
      rw [g3]
      dsimp only
      rw [e1]
      exact ⟨_, rfl⟩
    · obtain ⟨r, e1⟩ := find_let (cau := false) hb ha hf hD g4
      rw [g3]
      dsimp only
      rw [e1]
      exact ⟨_, rfl⟩
end Sat
