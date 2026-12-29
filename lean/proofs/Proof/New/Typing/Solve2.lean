/-
  **D2, first half: what the one answer of `Constr.solve` is.** `lv c`: the bounds `(name, lower?, type)` written in `c`. For each name the answer has
  the least upper bound of the lower ones and the greatest lower bound of the upper ones. So a constraint whose bounds are all in `c` is entailed
  by the answer of `c` (`entails_of`), and a name with both bounds `t` gets the type `t` (`solved_let`).
-/
import Proof.New.Typing.Solve1
import Batteries.Data.List.Perm
set_option linter.unusedVariables false
open Efc Efc.Enf
namespace Sat

theorem ge_self (a : Enftype) : Ge a a := ⟨Nat.le_refl _, Nat.le_refl _⟩

abbrev Lv := String × Bool × Enftype
mutual
def lv : Constr → List Lv
  | .TT | .FF | .disj _ => []
  | .geq s t => [(s, true, t)]
  | .leq s t => [(s, false, t)]
  | .conj cs => lvL cs
def lvL : List Constr → List Lv
  | [] => []
  | c :: cs => lv c ++ lvL cs
end
theorem lvL_eq : ∀ cs : List Constr, lvL cs = cs.flatMap lv
  | [] => rfl
  | c :: cs => by rw [lvL, lvL_eq cs, List.flatMap_cons]

/-! ## `acSimplify` keeps the bounds -/

mutual
theorem flat_lv : ∀ c : Constr, Plain c → lv (Constr.acFlatten c) = lv c
  | .TT, _ | .FF, _ | .geq _ _, _ | .leq _ _, _ => by unfold Constr.acFlatten; rfl
  | .disj _, h => by simp only [Plain] at h
  | .conj cs, h => by
    simp only [Plain] at h
    unfold Constr.acFlatten
    dsimp only
    generalize hG : List.flatMap _ (cs.map Constr.acFlatten) = l
    have key : lvL l = lvL cs := by
      rw [← hG, ← flat_lvL cs h]
      generalize cs.map Constr.acFlatten = ds
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        rw [List.flatMap_cons, lvL_eq, List.flatMap_append, ← lvL_eq, ← lvL_eq, ih, lvL]
        congr 1
        cases d <;> simp [lv, lvL]
    split
    · show [] = lvL cs; rw [← key]; rfl
    · rw [lv, ← key]; simp [lvL]
    · rw [lv, lv, key]
theorem flat_lvL : ∀ cs : List Constr, PlainL cs → lvL (cs.map Constr.acFlatten) = lvL cs
  | [], _ => rfl
  | c :: cs, h => by simp only [PlainL] at h; rw [List.map_cons, lvL, lvL, flat_lv c h.1, flat_lvL cs h.2]
end

mutual
theorem beq_lv (hb : EtEq) : ∀ a b : Constr, Constr.beq a b = true → lv a = lv b
  | .TT, b, h | .FF, b, h => by cases b <;> simp_all [Constr.beq]
  | .geq s t, b, h | .leq s t, b, h => by
    cases b <;> simp only [Constr.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, hb _ _ h.2]
  | .conj cs, b, h => by
    cases b <;> simp only [Constr.beq, Bool.false_eq_true] at h
    simp only [lv]; exact beq_lvL hb cs _ h
  | .disj cs, b, h => by
    cases b <;> simp only [Constr.beq, Bool.false_eq_true] at h
    simp only [lv]
theorem beq_lvL (hb : EtEq) : ∀ a b : List Constr, Constr.beqL a b = true → lvL a = lvL b
  | [], b, h => by cases b <;> simp_all [Constr.beqL]
  | c :: cs, b, h => by
    cases b <;> simp only [Constr.beqL, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [lvL, beq_lv hb c _ h.1, beq_lvL hb cs _ h.2]
end

theorem mem_lvL {x : Lv} {cs : List Constr} : x ∈ lvL cs ↔ ∃ c ∈ cs, x ∈ lv c := by rw [lvL_eq, List.mem_flatMap]

def dparts : Constr → List Constr
  | .disj d => d
  | c => [c]
theorem dparts_eq : ∀ {d : Constr}, Plain d → dparts d = [d]
  | .TT, _ | .FF, _ | .geq _ _, _ | .leq _ _, _ | .conj _, _ => rfl
  | .disj _, h => by simp only [Plain] at h

mutual
theorem simp_lv (hb : EtEq) {v : String → Enftype} : ∀ c : Constr, Plain c → Sat v c → ∀ x, x ∈ lv (Constr.acSimplify c) ↔ x ∈ lv c
  | .TT, _, _ | .FF, _, _ | .geq _ _, _, _ | .leq _ _, _, _ => fun x => by unfold Constr.acSimplify; rfl
  | .disj _, h, _ => by simp only [Plain] at h
  | .conj cs, h, hs => fun x => by
    simp only [Plain] at h
    simp only [Sat] at hs
    unfold Constr.acSimplify
    have h1 := simp_plainL cs h
    have hx := simp_lvL hb cs h hs x
    dsimp only
    split
    · rename_i e
      obtain ⟨c, hc, e⟩ := List.any_eq_true.1 e
      cases c <;> simp only [Bool.false_eq_true] at e
      have := all_iff.1 (simp_all' hb cs hs) _ hc
      simp only [Sat] at this
    · have hP : Plain (.conj (cs.map Constr.acSimplify)) := by simpa only [Plain] using h1
      have h2 := flat_plain _ hP
      have h3 := flat_lv _ hP
      split
      · rename_i e
        rw [e] at h2 h3
        simp only [Plain] at h2
        simp only [lv] at h3 ⊢
        change x ∈ lvL (Constr.dropWeaker dparts _) ↔ _
        obtain ⟨r, e1, h4, h5⟩ := drop_eq dparts _
        rw [e1, ← hx, ← h3, mem_lvL, mem_lvL]
        constructor
        · rintro ⟨c, hc, h⟩; exact ⟨c, h4 c hc, h⟩
        · rintro ⟨c, hc, h⟩
          obtain ⟨c', hc', h6⟩ := h5 c hc
          have p1 := plainL_iff.1 h2 c hc
          have p2 := plainL_iff.1 h2 c' (h4 c' hc')
          obtain ⟨y, hy, e⟩ := h6 c' (by rw [dparts_eq p2]; exact .head _)
          rw [dparts_eq p1, List.mem_singleton] at hy
          subst hy
          refine ⟨c', hc', ?_⟩
          rcases e with e | rfl
          · rw [beq_lv hb _ _ e]; exact h
          · exact h
      · rw [h3, lv]; exact hx
theorem simp_lvL (hb : EtEq) {v : String → Enftype} : ∀ cs : List Constr, PlainL cs → All v cs → ∀ x, x ∈ lvL (cs.map Constr.acSimplify) ↔ x ∈ lvL cs
  | [], _, _ => fun x => Iff.rfl
  | c :: cs, h, hs => fun x => by
    simp only [PlainL] at h
    simp only [All] at hs
    rw [List.map_cons, lvL, lvL, List.mem_append, List.mem_append, simp_lv hb c h.1 hs.1 x, simp_lvL hb cs h.2 hs.2 x]
end

/-! ## Least and greatest bounds -/

/-- `o` is the best bound of the types in `S`, for the order `R`. -/
def Best (R : Enftype → Enftype → Prop) (o : Option Enftype) (S : Enftype → Prop) : Prop :=
  (o = none → ∀ t, ¬ S t) ∧ ∀ l, o = some l → (∃ t, S t) ∧ (∀ t, S t → R l t) ∧ ∀ w, (∀ t, S t → R w t) → R w l
def Le (a b : Enftype) : Prop := Ge b a

theorem join_l (a b : Enftype) : Ge (etJoin a b) a := by
  obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; cases a <;> cases b <;> cases a' <;> cases b' <;> (constructor <;> decide)
theorem join_r (a b : Enftype) : Ge (etJoin a b) b := by
  obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; cases a <;> cases b <;> cases a' <;> cases b' <;> (constructor <;> decide)
theorem meet_l (a b : Enftype) : Ge a (etMeet a b) := by
  obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; cases a <;> cases b <;> cases a' <;> cases b' <;> (constructor <;> decide)
theorem meet_r (a b : Enftype) : Ge b (etMeet a b) := by
  obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; cases a <;> cases b <;> cases a' <;> cases b' <;> (constructor <;> decide)
theorem ge_antisymm {a b : Enftype} (h : Ge a b) (h' : Ge b a) : a = b := by
  obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b
  have h1 : a = b := by have := Nat.le_antisymm h.1 h'.1; cases a <;> cases b <;> first | rfl | cases this
  have h2 : a' = b' := by have := Nat.le_antisymm h.2 h'.2; cases a' <;> cases b' <;> first | rfl | cases this
  rw [h1, h2]

theorem best_same {R o S S'} (h : Best R o S) (h' : Best R o S') : Best R o fun t => S t ∨ S' t := by
  refine ⟨fun e t ht => ht.elim (h.1 e t) (h'.1 e t), fun l e => ?_⟩
  obtain ⟨⟨t, ht⟩, h1, h2⟩ := h.2 l e
  exact ⟨⟨t, .inl ht⟩, fun t ht => ht.elim (h1 t) ((h'.2 l e).2.1 t), fun w hw => h2 w fun t ht => hw t (.inl ht)⟩

theorem best_merge {R : Enftype → Enftype → Prop} {f : Enftype → Enftype → Enftype} (tr : ∀ {a b c}, R a b → R b c → R a c)
    (hl : ∀ a b, R (f a b) a) (hr : ∀ a b, R (f a b) b) (hm : ∀ {a b c}, R a b → R a c → R a (f b c)) {o o' S S'}
    (h : Best R o S) (h' : Best R o' S') : Best R (optMerge f o o') fun t => S t ∨ S' t := by
  cases o with
  | none =>
    have e : optMerge f none o' = o' := by cases o' <;> rfl
    rw [e]
    exact ⟨fun e t ht => ht.elim (h.1 rfl t) (h'.1 e t), fun l e => by
      obtain ⟨⟨t, ht⟩, h1, h2⟩ := h'.2 l e
      exact ⟨⟨t, .inr ht⟩, fun t ht => ht.elim (fun ht => (h.1 rfl t ht).elim) (h1 t), fun w hw => h2 w fun t ht => hw t (.inr ht)⟩⟩
  | some a => cases o' with
    | none =>
        refine ⟨fun e => (by cases e), fun l e => ?_⟩
        obtain ⟨⟨t, ht⟩, h1, h2⟩ := h.2 l e
        exact ⟨⟨t, .inl ht⟩, fun t ht => ht.elim (h1 t) (fun ht => (h'.1 rfl t ht).elim), fun w hw => h2 w fun t ht => hw t (.inl ht)⟩
    | some b =>
      refine ⟨fun e => (by cases e), fun l e => ?_⟩
      cases e
      obtain ⟨⟨t, ht⟩, h1, h2⟩ := h.2 a rfl
      obtain ⟨-, h3, h4⟩ := h'.2 b rfl
      exact ⟨⟨t, .inl ht⟩, fun t ht => ht.elim (fun ht => tr (hl a b) (h1 t ht)) fun ht => tr (hr a b) (h3 t ht),
        fun w hw => hm (h2 w fun t ht => hw t (.inl ht)) (h4 w fun t ht => hw t (.inr ht))⟩

/-- The bounds of the name `k` that are written in `L`. -/
def BestB (b : Bounds) (k : String) (L : List Lv) : Prop :=
  Best Ge b.lower (fun t => (k, true, t) ∈ L) ∧ Best Le b.upper (fun t => (k, false, t) ∈ L)

theorem bnd_eq (hb : EtEq) {b c : Bounds} (h : (b == c) = true) : b = c := by
  obtain ⟨l, u⟩ := b; obtain ⟨l', u'⟩ := c
  have h : ((l == l') && (u == u')) = true := h
  rw [Bool.and_eq_true] at h
  have key : ∀ {a b : Option Enftype}, (a == b) = true → a = b := by
    intro a b h
    cases a <;> cases b <;> first | rfl | (cases h; done) | exact congrArg some (hb _ _ h)
  rw [key h.1, key h.2]

theorem best_congr {R o S S'} (h : ∀ t, S t ↔ S' t) (hb : Best R o S) : Best R o S' := by
  have : S = S' := funext fun t => propext (h t)
  exact this ▸ hb

theorem merge_best (hb : EtEq) {b c d : Bounds} {k L L'} (h : BestB b k L) (h' : BestB c k L') (e : b.merge c = some d) : BestB d k (L ++ L') := by
  unfold Bounds.merge at e
  split at e
  · rename_i q
    cases e
    cases bnd_eq hb q
    exact ⟨best_congr (fun t => List.mem_append.symm) (best_same h.1 h'.1), best_congr (fun t => List.mem_append.symm) (best_same h.2 h'.2)⟩
  · dsimp only at e
    rcases ite_eq_iff.1 e with ⟨_, e⟩ | ⟨_, e⟩
    · cases e
    · cases e
      exact ⟨best_congr (fun t => List.mem_append.symm) (best_merge (R := Ge) (fun h h' => ge_trans h h') join_l join_r (fun h h' => ge_join h h') h.1 h'.1),
        best_congr (fun t => List.mem_append.symm) (best_merge (R := Le) (fun h h' => ge_trans h' h) meet_l meet_r (fun h h' => ge_meet h h') h.2 h'.2)⟩

/-! ## The answer -/

/-- `m` is the answer for the bounds `L`: each name of `L` once, in order, with its best bounds. -/
structure Ans (m : BMap) (L : List Lv) : Prop where
  sorted : (m.map (·.1)).Pairwise fun a b => a ≤ b
  nodup : (m.map (·.1)).Nodup
  names : ∀ k, k ∈ m.map (·.1) ↔ k ∈ L.map (·.1)
  best : ∀ p ∈ m, BestB p.2 p.1 L

theorem best_nil {R o S} (h : ∀ t, ¬ S t) (e : o = none) : Best R o S := ⟨fun _ => h, fun l e' => by rw [e] at e'; cases e'⟩
theorem best_one {R : Enftype → Enftype → Prop} (rf : ∀ a, R a a) {t : Enftype} {S : Enftype → Prop} (h : ∀ u, S u ↔ u = t) : Best R (some t) S := by
  refine ⟨fun e => (by cases e), fun l e => ?_⟩
  cases e
  exact ⟨⟨t, (h t).2 rfl⟩, fun u hu => by rw [(h u).1 hu]; exact rf _, fun w hw => hw t ((h t).2 rfl)⟩

theorem optM_of {α β : Type} {f : α → Option β} : ∀ {l : List α} {bs}, l.mapM f = some bs → List.Forall₂ (fun a b => f a = some b) l bs
  | [], bs, h => by cases h; exact .nil
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    cases e : f a with
    | none => rw [e] at h; cases h
    | some b => cases e' : l.mapM f with
      | none => rw [e, e'] at h; cases h
      | some cs => rw [e, e'] at h; cases h; exact .cons e (optM_of e')

theorem dups : ∀ (n : Nat) (l : List String), l.length ≤ n → l.eraseDups.Nodup ∧ l.eraseDups.Sublist l
  | _, [], _ => ⟨.nil, .slnil⟩
  | 0, _ :: _, h => absurd h (by simp)
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons]
    have hl := List.length_filter_le (fun b => !b == a) l
    obtain ⟨h1, h2⟩ := dups n (l.filter fun b => !b == a) (by simp at h; omega)
    refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, h1⟩, (h2.trans List.filter_sublist).cons₂ a⟩
    have := (List.mem_filter.1 (h2.subset hm)).2
    simp at this
theorem f2r {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons h1 _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, .head _, h1⟩
    · obtain ⟨a, ha, h⟩ := ih b hb; exact ⟨a, .tail _ ha, h⟩
theorem f2m {α β : Type} {R : α → β → Prop} {g : β → α} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (hg : ∀ a b, R a b → g b = a) : l'.map g = l := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, ih, hg _ _ h1]

/-- The names of the merged answers. -/
def keysOf (a b : BMap) : List String := (((a.map (·.1)) ++ (b.map (·.1))).mergeSort (fun x y => decide (x ≤ y))).eraseDups
theorem keys_mem {a b : BMap} {k} : k ∈ keysOf a b ↔ k ∈ a.map (·.1) ∨ k ∈ b.map (·.1) := by
  simp [keysOf, List.mem_eraseDups, List.mem_mergeSort]
theorem keys_nodup (a b : BMap) : (keysOf a b).Nodup := (dups _ _ (Nat.le_refl _)).1
theorem keys_sorted (a b : BMap) : (keysOf a b).Pairwise fun x y => x ≤ y := by
  have h := List.pairwise_mergeSort (le := fun x y : String => decide (x ≤ y)) (fun a b c h h' => by simp only [decide_eq_true_eq] at *; exact String.le_trans h h')
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact String.le_total _ _) ((a.map (·.1)) ++ (b.map (·.1)))
  exact (h.sublist (dups _ _ (Nat.le_refl _)).2).imp fun h => by simpa using h

theorem try_ans (hb : EtEq) {a b c : BMap} {L L'} (ha : Ans a L) (hb' : Ans b L') (e : tryMerge a b = some c) : Ans c (L ++ L') := by
  have h := optM_of (f := fun k => (do
    match a.find k, b.find k with
    | some c, some c' => return (k, ← c.merge c')
    | some c, none | none, some c => return (k, c)
    | none, none => none : Option (String × Bounds))) (l := keysOf a b) e
  have key : ∀ k p, (match a.find k, b.find k with
      | some c, some c' => (do return (k, ← c.merge c'))
      | some c, none | none, some c => some (k, c)
      | none, none => none : Option (String × Bounds)) = some p → p.1 = k ∧ BestB p.2 k (L ++ L') := by
    intro k p h
    have no : ∀ {m : BMap} {M : List Lv}, Ans m M → m.find k = none → ∀ x t, (k, x, t) ∉ M := by
      intro m M hm e x t ht
      obtain ⟨b, e'⟩ := find_some ((hm.names k).2 (List.mem_map.2 ⟨_, ht, rfl⟩))
      rw [e] at e'; cases e'
    cases ea : a.find k with
    | none => cases eb : b.find k with
      | none => rw [ea, eb] at h; cases h
      | some y =>
        rw [ea, eb] at h; cases h
        have h1 := hb'.best _ (find_mem eb)
        exact ⟨rfl, best_congr (fun t => by simp [no ha ea]) h1.1, best_congr (fun t => by simp [no ha ea]) h1.2⟩
    | some x => cases eb : b.find k with
      | none =>
        rw [ea, eb] at h; cases h
        have h1 := ha.best _ (find_mem ea)
        exact ⟨rfl, best_congr (fun t => by simp [no hb' eb]) h1.1, best_congr (fun t => by simp [no hb' eb]) h1.2⟩
      | some y =>
        rw [ea, eb] at h
        dsimp only at h
        cases em : x.merge y with
        | none => rw [em] at h; cases h
        | some d => rw [em] at h; cases h; exact ⟨rfl, merge_best hb (ha.best _ (find_mem ea)) (hb'.best _ (find_mem eb)) em⟩
  have hk : c.map (·.1) = keysOf a b := f2m h fun k p h => (key k p h).1
  refine ⟨hk ▸ keys_sorted a b, hk ▸ keys_nodup a b, fun k => ?_, fun p hp => ?_⟩
  · rw [hk, keys_mem, ha.names, hb'.names, List.map_append, List.mem_append]
  · obtain ⟨k, -, h1⟩ := f2r h p hp
    obtain ⟨e, h2⟩ := key k p h1
    rw [e]; exact h2

theorem cart_of {α β : Type} {a : List α} : ∀ {b : List β} {p : α × β}, p ∈ cartesian2 a b → p.1 ∈ a ∧ p.2 ∈ b
  | [], p, h => by cases h
  | y :: b, p, h => by
    rw [cartesian2] at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h; exact ⟨hx, .head _⟩
    · exact ⟨(cart_of h).1, .tail _ (cart_of h).2⟩

theorem ans_nil : Ans [] [] := ⟨.nil, .nil, fun _ => Iff.rfl, fun _ h => by cases h⟩

mutual
theorem solve_ans (hb : EtEq) : ∀ c : Constr, Plain c → ∀ m ∈ Constr.solve c, Ans m (lv c)
  | .TT, _, m, h => by simp only [Constr.solve, List.mem_singleton] at h; subst h; exact ans_nil
  | .FF, _, m, h => by simp only [Constr.solve, List.not_mem_nil] at h
  | .disj _, h, _, _ => by simp only [Plain] at h
  | .geq s t, _, m, h => by
    simp only [Constr.solve, List.mem_singleton] at h; subst h
    refine ⟨by simp, by simp, fun k => by simp [lv], fun p hp => ?_⟩
    rw [List.mem_singleton.1 hp]
    exact ⟨best_one ge_self fun u => by simp [lv], best_nil (fun u => by simp [lv]) rfl⟩
  | .leq s t, _, m, h => by
    simp only [Constr.solve, List.mem_singleton] at h; subst h
    refine ⟨by simp, by simp, fun k => by simp [lv], fun p hp => ?_⟩
    rw [List.mem_singleton.1 hp]
    exact ⟨best_nil (fun u => by simp [lv]) rfl, best_one (R := Le) ge_self fun u => by simp [lv]⟩
  | .conj [], _, m, h => by simp only [Constr.solve, List.mem_singleton] at h; subst h; exact ans_nil
  | .conj (c :: cs), hp, m, h => by
    simp only [Plain, PlainL] at hp
    unfold Constr.solve at h
    rw [lv, lvL]
    exact solve_ansL hb cs _ _ (solve_ans hb c hp.1) hp.2 m h
theorem solve_ansL (hb : EtEq) : ∀ (cs : List Constr) (sol : List BMap) (L : List Lv), (∀ m ∈ sol, Ans m L) → PlainL cs →
    ∀ m ∈ Constr.solveConj sol cs, Ans m (L ++ lvL cs)
  | [], sol, L, h, _, m, hm => by unfold Constr.solveConj at hm; rw [lvL, List.append_nil]; exact h m hm
  | c :: cs, sol, L, h, hp, m, hm => by
    simp only [PlainL] at hp
    unfold Constr.solveConj at hm
    rw [lvL, ← List.append_assoc]
    refine solve_ansL hb cs _ _ (fun m' h' => ?_) hp.2 m hm
    obtain ⟨⟨x, y⟩, h1, h2⟩ := List.mem_filterMap.1 h'
    obtain ⟨h3, h4⟩ := cart_of h1
    exact try_ans hb (h x h3) (solve_ans hb c hp.1 y h4) h2
end

/-! ## What `compileLets` asks of the answer -/

theorem find_of {m : BMap} (h : (m.map (·.1)).Nodup) {p} (hp : p ∈ m) : m.find p.1 = some p.2 := by
  induction m with
  | nil => cases hp
  | cons q m ih =>
    rw [List.map_cons, List.nodup_cons] at h
    unfold BMap.find
    rw [List.find?_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · have : (q.1 == p.1) = false := by
        rw [beq_eq_false_iff_ne]; intro e; exact h.1 (e ▸ List.mem_map_of_mem hp)
      rw [this]; exact ih h.2 hp

theorem best_ge {o o' S S'} (hs : ∀ t, S' t → S t) (h : Best Ge o S) (h' : Best Ge o' S') : optMerge etJoin o o' = o := by
  cases o' with
  | none => cases o <;> rfl
  | some b =>
    obtain ⟨⟨t, ht⟩, h1, h2⟩ := h'.2 b rfl
    cases o with
    | none => exact absurd (hs t ht) (h.1 rfl t)
    | some a =>
      have ga : Ge a b := h2 a fun t ht => (h.2 a rfl).2.1 t (hs t ht)
      exact congrArg some (ge_antisymm (join_l a b) (ge_join (ge_self a) ga))
theorem best_le {o o' S S'} (hs : ∀ t, S' t → S t) (h : Best Le o S) (h' : Best Le o' S') : optMerge etMeet o o' = o := by
  cases o' with
  | none => cases o <;> rfl
  | some b =>
    obtain ⟨⟨t, ht⟩, h1, h2⟩ := h'.2 b rfl
    cases o with
    | none => exact absurd (hs t ht) (h.1 rfl t)
    | some a =>
      have ga : Le a b := h2 a fun t ht => (h.2 a rfl).2.1 t (hs t ht)
      exact congrArg some (ge_antisymm (ge_meet (ge_self a) ga) (meet_l a b))

theorem et_refl (a : Enftype) : (a == a) = true := by
  obtain ⟨a, b⟩ := a; cases a <;> cases b <;> rfl
theorem bmap_refl (m : BMap) : (m == m) = true := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨k, l, u⟩ := p
    show ((k == k && (l == l && u == u)) && m == m) = true
    rw [ih]
    cases l <;> cases u <;> simp [et_refl]

/-- **The answer entails every constraint whose bounds are among its own.** -/
theorem entails_ans (hb : EtEq) {v : String → Enftype} {m m' : BMap} {L L'} (h : Ans m L) (h' : Ans m' L') (hf : Fits v m) (hs : ∀ x ∈ L', x ∈ L) :
    entails m m' = true := by
  have e : tryMerge m m' = some m := by
    have hk : keysOf m m' = m.map (·.1) := by
      have hp : (keysOf m m').Perm (m.map (·.1)) := (List.perm_ext_iff_of_nodup (keys_nodup _ _) h.nodup).2 fun k => by
        rw [keys_mem, h.names, h'.names]
        refine ⟨fun x => x.elim id fun x => ?_, .inl⟩
        obtain ⟨y, hy, e⟩ := List.mem_map.1 x
        exact List.mem_map.2 ⟨y, hs y hy, e⟩
      exact hp.eq_of_pairwise (fun a b _ _ => String.le_antisymm) (keys_sorted _ _) h.sorted
    show (keysOf m m').mapM _ = _
    rw [hk]
    have : ∀ l : BMap, (∀ p ∈ l, p ∈ m) → (l.map (·.1)).mapM (fun k => (do
        match m.find k, m'.find k with
        | some c, some c' => return (k, ← c.merge c')
        | some c, none | none, some c => return (k, c)
        | none, none => none : Option (String × Bounds))) = some l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p l ih =>
        rw [List.map_cons, List.mapM_cons, ih fun q hq => hl q (.tail _ hq)]
        have hp := hl p (.head _)
        rw [find_of h.nodup hp]
        cases e' : m'.find p.1 with
        | none => rfl
        | some b =>
          have b1 := h.best p hp
          have b2 := h'.best _ (find_mem e')
          have em : p.2.merge b = some p.2 := by
            unfold Bounds.merge
            split
            · rfl
            · dsimp only
              rw [best_ge (fun t ht => hs _ ht) b1.1 b2.1, best_le (fun t ht => hs _ ht) b1.2 b2.2, if_neg]
              have hm := hf p hp
              cases eu : p.2.upper with
              | none => simp
              | some u => cases el : p.2.lower with
                | none => simp
                | some l =>
                  have : etGeq u l = true := ge_geq (ge_trans (hm.2 u eu) (hm.1 l el))
                  simp [this]
          dsimp only
          rw [em]; rfl
    exact this m fun _ h => h
  unfold entails
  rw [e]
  exact bmap_refl m

/-- A name with both bounds `t` gets the type `t`. -/
theorem ans_let {v : String → Enftype} {m : BMap} {L k t b} (h : Ans m L) (hf : Fits v m) (hv : v k = t)
    (h1 : (k, true, t) ∈ L) (h2 : (k, false, t) ∈ L) (e : m.find k = some b) : b = ⟨some t, some t⟩ := by
  have hm := find_mem e
  have hb := h.best _ hm
  have hf := hf _ hm
  obtain ⟨l, u⟩ := b
  cases l with
  | none => exact absurd h1 (hb.1.1 rfl t)
  | some l => cases u with
    | none => exact absurd h2 (hb.2.1 rfl t)
    | some u =>
      have a1 := hf.1 l rfl
      have a2 := hf.2 u rfl
      rw [show v (k, (⟨some l, some u⟩ : Bounds)).1 = t from hv] at a1 a2
      have e1 : t = l := ge_antisymm a1 ((hb.1.2 l rfl).2.1 t h1)
      have e2 : u = t := ge_antisymm a2 ((hb.2.2 u rfl).2.1 t h2)
      rw [← e1, e2]
end Sat
