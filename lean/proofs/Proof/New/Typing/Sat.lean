/-
  **D1, first half: `Constr.solve` answers if some assignment of types satisfies the constraint.** `Sat v c`: the types `v` satisfy `c`.
  `solve_ok`: then `Constr.solve (Constr.acSimplify c)`, which the compiler asks, is not empty, and one of its answers has only bounds that `v` meets.
-/
import Proof.New.Typing.RuleClauses
import Efc.Extract
set_option linter.unusedVariables false
open Efc Efc.Enf
namespace Sat

/-! ## The order of the types -/

/-- `a` is at least `b`, by the numbers of the types. (`etGeq` compares with `==`.) -/
def Ge (a b : Enftype) : Prop := Sup.value b.1 ≤ Sup.value a.1 ∧ Cau.value b.2 ≤ Cau.value a.2
theorem ge_iff {a b : Enftype} : Ge a b ↔ Sup.value b.1 ≤ Sup.value a.1 ∧ Cau.value b.2 ≤ Cau.value a.2 := Iff.rfl
theorem ge_geq {a b : Enftype} (h : Ge a b) : etGeq a b = true := by
  obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b
  have h1 : Sup.join a b = a := by
    have := h.1; dsimp only at this
    unfold Sup.join; split
    · cases a <;> cases b <;> simp_all [Sup.value]
    · rfl
  have h2 : Cau.join a' b' = a' := by
    have := h.2; dsimp only at this
    unfold Cau.join; split
    · cases a' <;> cases b' <;> simp_all [Cau.value]
    · rfl
  have e : etJoin (a, a') (b, b') = (a, a') := by unfold etJoin; dsimp only; rw [h1, h2]
  unfold etGeq; rw [e]
  cases a <;> cases a' <;> rfl
theorem ge_trans {a b c : Enftype} (h : Ge a b) (h' : Ge b c) : Ge a c := by
  rw [ge_iff] at *; omega
theorem ge_join {a b c : Enftype} (h : Ge a b) (h' : Ge a c) : Ge a (etJoin b c) := by
  rw [ge_iff] at *
  unfold etJoin Sup.join Cau.join
  constructor <;> dsimp only <;> split <;> omega
theorem ge_meet {a b c : Enftype} (h : Ge b a) (h' : Ge c a) : Ge (etMeet b c) a := by
  rw [ge_iff] at *
  unfold etMeet Sup.meet Cau.meet
  constructor <;> dsimp only <;> split <;> omega

/-! ## What satisfies a constraint -/

variable (v : String → Enftype)

mutual
def Sat : Constr → Prop
  | .TT => True
  | .FF => False
  | .geq s t => Ge (v s) t
  | .leq s t => Ge t (v s)
  | .conj cs => All cs
  | .disj cs => Ex cs
def All : List Constr → Prop
  | [] => True
  | c :: cs => Sat c ∧ All cs
def Ex : List Constr → Prop
  | [] => False
  | c :: cs => Sat c ∨ Ex cs
end
variable {v}
theorem all_iff : ∀ {cs : List Constr}, All v cs ↔ ∀ c ∈ cs, Sat v c
  | [] => by simp [All]
  | c :: cs => by simp [All, all_iff (cs := cs)]
theorem ex_iff : ∀ {cs : List Constr}, Ex v cs ↔ ∃ c ∈ cs, Sat v c
  | [] => by simp [Ex]
  | c :: cs => by simp [Ex, ex_iff (cs := cs)]

/-- As the condition on constraints for `aux`. -/
def cc (v : String → Enftype) : AuxRules.CC := ⟨Sat v, by simp only [Sat], by intro cs h; simp only [Sat]; exact all_iff.2 h⟩

/-! ## `acSimplify` keeps it -/

mutual
theorem flat_sat : ∀ c : Constr, Sat v c → Sat v (Constr.acFlatten c)
  | .TT, h | .FF, h | .geq _ _, h | .leq _ _, h => by unfold Constr.acFlatten; exact h
  | .conj cs, h => by
    simp only [Sat] at h
    unfold Constr.acFlatten
    dsimp only
    generalize hG : List.flatMap _ (cs.map Constr.acFlatten) = l
    have key : All v l := by
      refine all_iff.2 fun c hc => ?_
      rw [← hG] at hc
      obtain ⟨d, hd, hc⟩ := List.mem_flatMap.1 hc
      have hd := flat_all cs h d hd
      split at hc
      · simp only [Sat] at hd; exact all_iff.1 hd c hc
      · cases hc
      · rw [List.mem_singleton.1 hc]; exact hd
    split
    · simp only [Sat]
    · simp only [All, and_true] at key; exact key
    · simpa only [Sat] using key
  | .disj cs, h => by
    simp only [Sat] at h
    unfold Constr.acFlatten
    dsimp only
    generalize hG : List.flatMap _ (cs.map Constr.acFlatten) = l
    have key : Ex v l := by
      obtain ⟨d, hd, h⟩ := flat_ex cs h
      rw [← hG]
      by_cases hs : ∃ xs, d = .disj xs
      · obtain ⟨xs, rfl⟩ := hs
        simp only [Sat] at h
        obtain ⟨c, hc, h⟩ := ex_iff.1 h
        exact ex_iff.2 ⟨c, List.mem_flatMap.2 ⟨_, hd, hc⟩, h⟩
      · refine ex_iff.2 ⟨d, List.mem_flatMap.2 ⟨_, hd, ?_⟩, h⟩
        cases d <;> first | exact absurd ⟨_, rfl⟩ hs | (simp only [Sat] at h; done) | simp
    split
    · simp only [Ex] at key
    · simp only [Ex, or_false] at key; exact key
    · simpa only [Sat] using key
theorem flat_all : ∀ cs : List Constr, All v cs → ∀ d ∈ cs.map Constr.acFlatten, Sat v d
  | [], _, d, hd => by simp at hd
  | c :: cs, h, d, hd => by
    simp only [All] at h
    rw [List.map_cons] at hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact flat_sat c h.1
    · exact flat_all cs h.2 d hd
theorem flat_ex : ∀ cs : List Constr, Ex v cs → ∃ d ∈ cs.map Constr.acFlatten, Sat v d
  | [], h => by simp only [Ex] at h
  | c :: cs, h => by
    simp only [Ex] at h
    rw [List.map_cons]
    rcases h with h | h
    · exact ⟨_, .head _, flat_sat c h⟩
    · obtain ⟨d, h1, h2⟩ := flat_ex cs h; exact ⟨d, .tail _ h1, h2⟩
end

/-- `==` on types is equality (`etEq`; the lemmas below take it as an argument). -/
def EtEq : Prop := ∀ a b : Enftype, (a == b) = true → a = b

theorem sup_eq (a b : Efc.Sup) (h : (a == b) = true) : a = b := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
theorem cau_eq (a b : Efc.Cau) (h : (a == b) = true) : a = b := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
theorem etEq : EtEq := fun a b h => by
  have h : (a.1 == b.1 && a.2 == b.2) = true := h
  rw [Bool.and_eq_true] at h
  exact Prod.ext (sup_eq _ _ h.1) (cau_eq _ _ h.2)

theorem has_mem {d : List Constr} {x : Constr} (h : d.contains x = true) : ∃ y ∈ d, (x == y) = true := List.contains_iff_exists_mem_beq.1 h

mutual
theorem beq_sat (hb : EtEq) : ∀ a b : Constr, Constr.beq a b = true → (Sat v a ↔ Sat v b)
  | .TT, b, h | .FF, b, h => by cases b <;> simp_all [Constr.beq]
  | .geq s t, b, h | .leq s t, b, h => by
    cases b <;> simp only [Constr.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, hb _ _ h.2]
  | .conj cs, b, h => by
    cases b <;> simp only [Constr.beq, Bool.false_eq_true] at h
    simp only [Sat]; exact (beq_all hb cs _ h).1
  | .disj cs, b, h => by
    cases b <;> simp only [Constr.beq, Bool.false_eq_true] at h
    simp only [Sat]; exact (beq_all hb cs _ h).2
theorem beq_all (hb : EtEq) : ∀ a b : List Constr, Constr.beqL a b = true → (All v a ↔ All v b) ∧ (Ex v a ↔ Ex v b)
  | [], b, h => by cases b <;> simp_all [Constr.beqL]
  | c :: cs, b, h => by
    cases b <;> simp only [Constr.beqL, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [All, Ex, beq_sat hb c _ h.1, (beq_all hb cs _ h.2).1, (beq_all hb cs _ h.2).2, and_self]
end

/-- `dropWeaker` keeps some of the constraints, and for each one that goes, one whose parts are among its parts. -/
theorem drop_sub (parts : Constr → List Constr) : ∀ cs : List Constr, ∃ r : List Constr,
    (cs.foldr (fun c (p : List Constr × List (List Constr)) =>
      let d := parts c
      if p.2.any (fun d' => d'.all fun x => d.contains x) then (p.1, p.2) else (c :: p.1, d :: p.2)) ([], [])) = (r, r.map parts) ∧
    (∀ c ∈ r, c ∈ cs) ∧ ∀ c ∈ cs, ∃ c' ∈ r, ∀ x ∈ parts c', ∃ y ∈ parts c, (x == y) = true ∨ x = y
  | [] => ⟨[], rfl, by simp, by simp⟩
  | c :: cs => by
    obtain ⟨r, h1, h2, h3⟩ := drop_sub parts cs
    rw [List.foldr_cons, h1]
    dsimp only
    split
    · rename_i h
      obtain ⟨d', hd, h⟩ := List.any_eq_true.1 h
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hd
      refine ⟨r, rfl, fun x hx => .tail _ (h2 x hx), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · refine ⟨c', hc', fun y hy => ?_⟩
        obtain ⟨z, hz, e⟩ := has_mem (List.all_eq_true.1 h y hy)
        exact ⟨z, hz, .inl e⟩
      · exact h3 x hx
    · refine ⟨c :: r, rfl, fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .head _
        · exact .tail _ (h2 x hx)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨x, .head _, fun y hy => ⟨y, hy, .inr rfl⟩⟩
        · obtain ⟨c', h4, h5⟩ := h3 x hx; exact ⟨c', .tail _ h4, h5⟩

theorem drop_eq (parts : Constr → List Constr) (cs : List Constr) : ∃ r, Constr.dropWeaker parts cs = r ∧
    (∀ c ∈ r, c ∈ cs) ∧ ∀ c ∈ cs, ∃ c' ∈ r, ∀ x ∈ parts c', ∃ y ∈ parts c, (x == y) = true ∨ x = y := by
  obtain ⟨r, h1, h2⟩ := drop_sub parts cs
  exact ⟨r, congrArg Prod.fst h1, h2⟩

mutual
theorem simp_sat (hb : EtEq) : ∀ c : Constr, Sat v c → Sat v (Constr.acSimplify c)
  | .TT, h | .FF, h | .geq _ _, h | .leq _ _, h => by unfold Constr.acSimplify; exact h
  | .conj cs, h => by
    simp only [Sat] at h
    unfold Constr.acSimplify
    have h1 := simp_all' hb cs h
    dsimp only
    split
    · rename_i e
      obtain ⟨c, hc, e⟩ := List.any_eq_true.1 e
      cases c <;> simp only [Bool.false_eq_true] at e
      exact all_iff.1 h1 _ hc
    · have h2 := flat_sat (v := v) (.conj (cs.map Constr.acSimplify)) (by simpa only [Sat] using h1)
      split
      · rename_i e
        rw [e] at h2
        simp only [Sat] at h2 ⊢
        obtain ⟨r, e1, h3, -⟩ := drop_eq _ _
        rw [e1]
        exact all_iff.2 fun c hc => all_iff.1 h2 c (h3 c hc)
      · exact h2
  | .disj cs, h => by
    simp only [Sat] at h
    unfold Constr.acSimplify
    have h1 := simp_ex hb cs h
    dsimp only
    split
    · trivial
    · have h2 := flat_sat (v := v) (.disj (cs.map Constr.acSimplify)) (by simpa only [Sat] using h1)
      split
      · rename_i e
        rw [e] at h2
        simp only [Sat] at h2 ⊢
        obtain ⟨r, e1, -, h3⟩ := drop_eq _ _
        rw [e1]
        have h0 : ∀ c, Sat v c ↔ ∀ x ∈ (match c with | .conj d => d | c => [c] : List Constr), Sat v x := by
          intro c
          cases c <;> first | (simp only [Sat]; exact all_iff) | exact ⟨fun h x hx => List.mem_singleton.1 hx ▸ h, fun h => h _ (.head _)⟩
        obtain ⟨c, hc, h2⟩ := ex_iff.1 h2
        obtain ⟨c', hc', h4⟩ := h3 c hc
        refine ex_iff.2 ⟨c', hc', (h0 c').2 fun x hx => ?_⟩
        obtain ⟨y, hy, e⟩ := h4 x hx
        rcases e with e | rfl
        · exact (beq_sat hb x y e).2 ((h0 c).1 h2 y hy)
        · exact (h0 c).1 h2 _ hy
      · exact h2
theorem simp_all' (hb : EtEq) : ∀ cs : List Constr, All v cs → All v (cs.map Constr.acSimplify)
  | [], h => h
  | c :: cs, h => by simp only [All, List.map_cons] at h ⊢; exact ⟨simp_sat hb c h.1, simp_all' hb cs h.2⟩
theorem simp_ex (hb : EtEq) : ∀ cs : List Constr, Ex v cs → Ex v (cs.map Constr.acSimplify)
  | [], h => h
  | c :: cs, h => by simp only [Ex, List.map_cons] at h ⊢; exact h.imp (simp_sat hb c) (simp_ex hb cs)
end

/-! ## `solve` -/

/-- The type `t` meets the bounds. -/
def Meets (t : Enftype) (b : Bounds) : Prop := (∀ l, b.lower = some l → Ge t l) ∧ ∀ u, b.upper = some u → Ge u t
def Fits (v : String → Enftype) (m : BMap) : Prop := ∀ p ∈ m, Meets (v p.1) p.2

theorem merge_ok {t : Enftype} {b c : Bounds} (hb : Meets t b) (hc : Meets t c) : ∃ d, b.merge c = some d ∧ Meets t d := by
  unfold Bounds.merge
  split
  · exact ⟨b, rfl, hb⟩
  · obtain ⟨bl, bu⟩ := b; obtain ⟨cl, cu⟩ := c
    have hl : ∀ l, optMerge etJoin bl cl = some l → Ge t l := by
      intro l h
      cases bl <;> cases cl <;> simp only [optMerge, reduceCtorEq, Option.some.injEq] at h <;> subst h
      · exact hc.1 _ rfl
      · exact hb.1 _ rfl
      · exact ge_join (hb.1 _ rfl) (hc.1 _ rfl)
    have hu : ∀ u, optMerge etMeet bu cu = some u → Ge u t := by
      intro u h
      cases bu <;> cases cu <;> simp only [optMerge, reduceCtorEq, Option.some.injEq] at h <;> subst h
      · exact hc.2 _ rfl
      · exact hb.2 _ rfl
      · exact ge_meet (hb.2 _ rfl) (hc.2 _ rfl)
    dsimp only
    rw [if_neg]
    · exact ⟨_, rfl, hl, hu⟩
    · cases e1 : optMerge etMeet bu cu with
      | none => simp
      | some u => cases e2 : optMerge etJoin bl cl with
        | none => simp
        | some l =>
          have : etGeq u l = true := ge_geq (ge_trans (hu u e1) (hl l e2))
          simp [this]

theorem find_mem {m : BMap} {k b} (h : m.find k = some b) : (k, b) ∈ m := by
  unfold BMap.find at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hp
  rw [← eq_of_beq this]; exact List.mem_of_find?_eq_some hp
theorem find_some {m : BMap} {k} (h : k ∈ m.map (·.1)) : ∃ b, m.find k = some b := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  unfold BMap.find
  cases e : List.find? (·.1 == p.1) m with
  | none => exact absurd (List.find?_eq_none.1 e p hp) (by simp)
  | some q => exact ⟨_, rfl⟩

theorem optM {α β : Type} {f : α → Option β} {P : β → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b ∧ P b) → ∃ bs, l.mapM f = some bs ∧ ∀ b ∈ bs, P b
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb, hp⟩ := h a (.head _)
    obtain ⟨bs, hs, hq⟩ := optM (l := l) fun x hx => h x (.tail _ hx)
    exact ⟨b :: bs, by rw [List.mapM_cons, hb, hs]; rfl, by simpa using ⟨hp, hq⟩⟩

theorem try_ok {a b : BMap} (ha : Fits v a) (hb : Fits v b) : ∃ c, tryMerge a b = some c ∧ Fits v c := by
  unfold tryMerge
  refine optM fun k hk => ?_
  have hk : k ∈ a.map (·.1) ++ b.map (·.1) := by simpa [List.mem_eraseDups, List.mem_mergeSort] using hk
  cases ea : a.find k with
  | none => cases eb : b.find k with
    | none =>
      rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨_, e⟩ := find_some hk; rw [e] at ea; cases ea
      · obtain ⟨_, e⟩ := find_some hk; rw [e] at eb; cases eb
    | some y => exact ⟨(k, y), rfl, hb (k, y) (find_mem eb)⟩
  | some x => cases eb : b.find k with
    | none => exact ⟨(k, x), rfl, ha (k, x) (find_mem ea)⟩
    | some y =>
      obtain ⟨d, h1, h2⟩ := merge_ok (ha (k, x) (find_mem ea)) (hb (k, y) (find_mem eb))
      exact ⟨(k, d), by show (x.merge y).bind (fun d => some (k, d)) = _; rw [h1]; rfl, h2⟩

theorem cart_mem {α β : Type} {a : List α} {x : α} (ha : x ∈ a) : ∀ {b : List β} {y : β}, y ∈ b → (x, y) ∈ cartesian2 a b
  | h :: t, y, hy => by
    rw [cartesian2]
    rcases List.mem_cons.1 hy with rfl | hy
    · exact List.mem_append_left _ (List.mem_map.2 ⟨x, ha, rfl⟩)
    · exact List.mem_append_right _ (cart_mem ha hy)

mutual
theorem solve_sat : ∀ c : Constr, Sat v c → ∃ m ∈ Constr.solve c, Fits v m
  | .TT, _ => ⟨[], by simp [Constr.solve], by simp [Fits]⟩
  | .FF, h => by simp only [Sat] at h
  | .geq s t, h => ⟨_, by unfold Constr.solve; exact .head _, by
      intro p hp; rw [List.mem_singleton.1 hp]
      simp only [Sat] at h
      exact ⟨fun l e => (by cases e; exact h), fun u e => (by cases e)⟩⟩
  | .leq s t, h => ⟨_, by unfold Constr.solve; exact .head _, by
      intro p hp; rw [List.mem_singleton.1 hp]
      simp only [Sat] at h
      exact ⟨fun l e => (by cases e), fun u e => (by cases e; exact h)⟩⟩
  | .conj [], _ => ⟨[], by simp [Constr.solve], by simp [Fits]⟩
  | .conj (c :: cs), h => by
    simp only [Sat, All] at h
    unfold Constr.solve
    exact solve_all cs _ (solve_sat c h.1) h.2
  | .disj cs, h => by
    simp only [Sat] at h
    unfold Constr.solve
    exact solve_ex cs h
theorem solve_all : ∀ (cs : List Constr) (sol : List BMap), (∃ m ∈ sol, Fits v m) → All v cs → ∃ m ∈ Constr.solveConj sol cs, Fits v m
  | [], sol, h, _ => by unfold Constr.solveConj; exact h
  | c :: cs, sol, h, hs => by
    simp only [All] at hs
    unfold Constr.solveConj
    refine solve_all cs _ ?_ hs.2
    obtain ⟨m, hm, h1⟩ := h
    obtain ⟨m', hm', h2⟩ := solve_sat c hs.1
    obtain ⟨d, h3, h4⟩ := try_ok h1 h2
    exact ⟨d, List.mem_filterMap.2 ⟨(m, m'), cart_mem hm hm', h3⟩, h4⟩
theorem solve_ex : ∀ cs : List Constr, Ex v cs → ∃ m ∈ Constr.solveDisj cs, Fits v m
  | [], h => by simp only [Ex] at h
  | c :: cs, h => by
    simp only [Ex] at h
    unfold Constr.solveDisj
    rcases h with h | h
    · obtain ⟨m, h1, h2⟩ := solve_sat c h; exact ⟨m, List.mem_append_left _ h1, h2⟩
    · obtain ⟨m, h1, h2⟩ := solve_ex cs h; exact ⟨m, List.mem_append_right _ h1, h2⟩
end

/-- **The compiler's question has an answer that `v` meets.** -/
theorem solve_ok (hb : EtEq) {c : Constr} (h : Sat v c) : ∃ m ∈ Constr.solve (Constr.acSimplify c), Fits v m := solve_sat _ (simp_sat hb c h)
theorem solve_ne (hb : EtEq) {c : Constr} (h : Sat v c) : ∃ m l, Constr.solve (Constr.acSimplify c) = m :: l := by
  obtain ⟨m, h, -⟩ := solve_ok hb h
  cases e : Constr.solve (Constr.acSimplify c) with
  | nil => rw [e] at h; cases h
  | cons m l => exact ⟨m, l, rfl⟩
end Sat
