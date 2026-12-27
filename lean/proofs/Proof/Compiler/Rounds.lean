/-
  **The rounds of `predMap` and `monMaps` end** (`Enf.rounds`), if every let reads only lets before it:
  as many rounds as there are lets are enough, so neither ever says `Enf.circle` then.
-/
import Efc.Compile

namespace EnfflashVerified.Rounds
open Efc Efc.Enf

/-! ### Rounds of updates, in general -/

section General
variable {α σ γ : Type} (get : σ → String → γ) (up : σ → α → σ) (keys names : α → List String)

/-- `up s a` writes only `keys a`, and what it writes depends only on the values of `names a`. -/
structure Local : Prop where
  other : ∀ s a k, k ∉ keys a → get (up s a) k = get s k
  own : ∀ s s' a, (∀ n ∈ names a, get s n = get s' n) → ∀ k ∈ keys a, get (up s a) k = get (up s' a) k

variable {get up keys names} (H : Local get up keys names)
include H

theorem foldl_other : ∀ (l : List α) (s : σ) (k : String), (∀ a ∈ l, k ∉ keys a) → get (l.foldl up s) k = get s k
  | [], _, _, _ => rfl
  | a :: l, s, k, h => by
    rw [List.foldl_cons, foldl_other l _ k fun b hb => h b (List.mem_cons_of_mem _ hb), H.other _ _ _ (h a (List.mem_cons_self ..))]

/-- In a round from `s`, `a` reads for each name its value before or after the round. -/
theorem foldl_own {l : List α} (hd : l.Pairwise fun a b => ∀ k ∈ keys a, k ∉ keys b) {a : α} (ha : a ∈ l) (s : σ) :
    ∃ p : σ, (∀ n, get p n = get s n ∨ get p n = get (l.foldl up s) n) ∧
      ∀ k ∈ keys a, get (l.foldl up s) k = get (up p a) k := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
  rw [List.pairwise_append, List.pairwise_cons] at hd
  obtain ⟨-, ⟨h2, -⟩, h12⟩ := hd
  refine ⟨l1.foldl up s, fun n => ?_, fun k hk => ?_⟩
  · by_cases hn : ∃ b ∈ l1, n ∈ keys b
    · obtain ⟨b, hb, hnb⟩ := hn
      right
      rw [List.foldl_append]
      exact (foldl_other H _ _ n fun c hc => h12 b hb c hc n hnb).symm
    · left; exact foldl_other H _ _ n fun b hb h => hn ⟨b, hb, h⟩
  · rw [List.foldl_append, List.foldl_cons]
    exact foldl_other H _ _ k fun b hb => h2 b hb k hk

/-- After `rk a + 1` rounds the keys of `a` keep their values. -/
theorem stable {l : List α} (hd : l.Pairwise fun a b => ∀ k ∈ keys a, k ∉ keys b) (rk : α → Nat)
    (hrk : ∀ a ∈ l, ∀ n ∈ names a, ∀ b ∈ l, n ∈ keys b → rk b < rk a) (x : Nat → σ)
    (hx : ∀ t, x (t + 1) = l.foldl up (x t)) :
    ∀ r, ∀ a ∈ l, rk a = r → ∀ t, r < t → ∀ k ∈ keys a, get (x (t + 1)) k = get (x t) k := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro a ha har t ht k hk
    obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    obtain ⟨p, hp, ep⟩ := foldl_own H hd ha (x (t + 1))
    obtain ⟨q, hq, eq⟩ := foldl_own H hd ha (x t)
    rw [← hx] at hp ep; rw [← hx] at hq eq
    rw [ep k hk, eq k hk]
    refine H.own _ _ _ (fun n hn => ?_) k hk
    have e : ∀ u, t ≤ u → get (x (u + 1)) n = get (x u) n := fun u hu => by
      by_cases hb : ∃ b ∈ l, n ∈ keys b
      · obtain ⟨b, hb, hnb⟩ := hb
        have := hrk a ha n hn b hb hnb
        exact ih (rk b) (har ▸ this) b hb rfl u (by omega) n hnb
      · rw [hx]; exact foldl_other H _ _ n fun b hb' h => hb ⟨b, hb', h⟩
    have h0 := e t (Nat.le_refl _); have h1 := e (t + 1) (by omega)
    rcases hp n with h | h <;> rcases hq n with h' | h' <;> simp only [h, h', h0, h1]

/-- **As many rounds as there are lets are enough.** -/
theorem rounds_some {l : List α} (hd : l.Pairwise fun a b => ∀ k ∈ keys a, k ∉ keys b) (rk : α → Nat)
    (hrk : ∀ a ∈ l, ∀ n ∈ names a, ∀ b ∈ l, n ∈ keys b → rk b < rk a) (hl : ∀ a ∈ l, rk a < l.length)
    {same : σ → σ → Bool} (hs : ∀ s s', (∀ k, get s k = get s' k) → same s s' = true) (s0 : σ) :
    ∃ y, rounds same (l.foldl up) l.length s0 = some y := by
  let x : Nat → σ := fun t => Nat.rec s0 (fun _ s => l.foldl up s) t
  have hx : ∀ t, x (t + 1) = l.foldl up (x t) := fun t => rfl
  have key : ∀ n t, l.length ≤ n + t → ∃ y, rounds same (l.foldl up) n (x t) = some y := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have : same (x t) (l.foldl up (x t)) = true := hs _ _ fun k => by
        rw [← hx]
        by_cases hb : ∃ b ∈ l, k ∈ keys b
        · obtain ⟨b, hb, hkb⟩ := hb
          exact (stable H hd rk hrk x hx _ b hb rfl t (by have := hl b hb; omega) k hkb).symm
        · rw [hx]; exact (foldl_other H _ _ k fun b hb' h => hb ⟨b, hb', h⟩).symm
      exact ⟨x t, by rw [rounds]; simp only [this, if_true]⟩
    | succ n ih =>
      intro t ht
      rw [rounds]
      split
      · exact ⟨_, rfl⟩
      · rw [← hx]; exact ih (t + 1) (by omega)
  exact key l.length 0 (by omega)
end General

/-! ### `predicates` and `nonMonotone` depend on the names they read -/

/-- The same value for each name of `ns`. -/
def Same (ns : List String) (a b : SMap) : Prop := ∀ n ∈ ns, a[n]? = b[n]?

theorem Same.sub {ns ms : List String} {a b : SMap} (h : Same ns a b) (hs : ∀ n ∈ ms, n ∈ ns) : Same ms a b :=
  fun n hn => h n (hs n hn)

theorem Same.insert {ns : List String} {a b : SMap} (h : Same ns a b) (k : String) (v : List String) :
    Same ns (a.insert k v) (b.insert k v) := fun n hn => by
  simp only [Std.HashMap.getElem?_insert]; split
  · rfl
  · exact h n hn

mutual
theorem predicates_congr : ∀ (f : TF) {a b : SMap}, Same (fNames f) a b → predicates a f = predicates b f
  | .mk f _, a, b, h => by rw [predicates, predicates]; exact predicatesF_congr f h

theorem predicatesF_congr : ∀ (f : Form TVar Unit) {a b : SMap}, Same (formNames f) a b → predicatesF a f = predicatesF b f
  | .TT, _, _, _ | .FF, _, _, _ | .eqConst .., _, _, _ => by simp only [predicatesF]
  | .pred r _, a, b, h => by
    simp only [predicatesF, Std.HashMap.getD_eq_getD_getElem?, h r (by simp [formNames])]
  | .flet r _ _ g k, a, b, h => by
    simp only [predicatesF]
    rw [predicates_congr g (h.sub fun n hn => by simp [formNames, hn])]
    exact predicates_congr k ((h.sub fun n hn => by simp [formNames, hn]).insert _ _)
  | .pred' _ _ g, a, b, h | .flet' _ _ _ _ g, a, b, h | .neg g, a, b, h | .exists _ g, a, b, h
  | .forall _ g, a, b, h | .prev _ g, a, b, h | .next _ g, a, b, h | .once _ g, a, b, h | .eventually _ g, a, b, h
  | .historically _ g, a, b, h | .always _ g, a, b, h | .agg _ _ _ _ g, a, b, h | .top _ _ _ _ g, a, b, h
  | .type g _, a, b, h | .label _ g, a, b, h => by
    simp only [predicatesF]; exact predicates_congr g (h.sub fun n hn => by simp [formNames, hn])
  | .imp _ g k, a, b, h | .since _ _ g k, a, b, h | .until _ _ g k, a, b, h => by
    simp only [predicatesF]
    rw [predicates_congr g (h.sub fun n hn => by simp [formNames, hn]), predicates_congr k (h.sub fun n hn => by simp [formNames, hn])]
  | .and _ gs, a, b, h | .or _ gs, a, b, h => by
    simp only [predicatesF]; rw [predicatesL_congr gs (h.sub fun n hn => by simpa [formNames] using hn)]

theorem predicatesL_congr : ∀ (fs : List TF) {a b : SMap}, Same (fNamesL fs) a b → predicatesL a fs = predicatesL b fs
  | [], _, _, _ => by simp only [predicatesL]
  | f :: fs, a, b, h => by
    simp only [predicatesL]
    rw [predicates_congr f (h.sub fun n hn => by simp [fNamesL, hn]), predicatesL_congr fs (h.sub fun n hn => by simp [fNamesL, hn])]
end

mutual
theorem nonMonotone_congr : ∀ (f : TF) {a b a' b' : SMap} (i j : List String), Same (fNames f) a b → Same (fNames f) a' b' →
    EF.nonMonotone a a' i j f = EF.nonMonotone b b' i j f
  | .mk f _, a, b, a', b', i, j, h, h' => by rw [EF.nonMonotone, EF.nonMonotone]; exact nonMonotoneF_congr f i j h h'

theorem nonMonotoneF_congr : ∀ (f : Form TVar Unit) {a b a' b' : SMap} (i j : List String), Same (formNames f) a b →
    Same (formNames f) a' b' → EF.nonMonotoneF a a' i j f = EF.nonMonotoneF b b' i j f
  | .TT, _, _, _, _, _, _, _, _ | .FF, _, _, _, _, _, _, _, _ | .eqConst .., _, _, _, _, _, _, _, _ => by simp only [EF.nonMonotoneF]
  | .pred r _, a, b, a', b', i, j, h, h' => by
    have e : a.get? r = b.get? r := h r (by simp [formNames])
    have e' : a'.get? r = b'.get? r := h' r (by simp [formNames])
    simp only [EF.nonMonotoneF, e, e']
  | .flet r _ _ g k, a, b, a', b', i, j, h, h' => by
    simp only [EF.nonMonotoneF]
    rw [nonMonotone_congr g i j (h.sub fun n hn => by simp [formNames, hn]) (h'.sub fun n hn => by simp [formNames, hn])]
    exact nonMonotone_congr k _ _ ((h.sub fun n hn => by simp [formNames, hn]).insert _ _)
      ((h'.sub fun n hn => by simp [formNames, hn]).insert _ _)
  | .agg .., _, _, _, _, _, _, _, _ | .top .., _, _, _, _, _, _, _, _ => by simp only [EF.nonMonotoneF]
  | .neg g, a, b, a', b', i, j, h, h' | .pred' _ _ g, a, b, a', b', i, j, h, h' | .flet' _ _ _ _ g, a, b, a', b', i, j, h, h'
  | .exists _ g, a, b, a', b', i, j, h, h' | .forall _ g, a, b, a', b', i, j, h, h' | .prev _ g, a, b, a', b', i, j, h, h'
  | .next _ g, a, b, a', b', i, j, h, h' | .once _ g, a, b, a', b', i, j, h, h' | .eventually _ g, a, b, a', b', i, j, h, h'
  | .historically _ g, a, b, a', b', i, j, h, h' | .always _ g, a, b, a', b', i, j, h, h' | .type g _, a, b, a', b', i, j, h, h'
  | .label _ g, a, b, a', b', i, j, h, h' => by
    simp only [EF.nonMonotoneF]
    rw [nonMonotone_congr g _ _ (h.sub fun n hn => by simp [formNames, hn]) (h'.sub fun n hn => by simp [formNames, hn])]
  | .imp _ g k, a, b, a', b', i, j, h, h' | .since _ _ g k, a, b, a', b', i, j, h, h' | .until _ _ g k, a, b, a', b', i, j, h, h' => by
    simp only [EF.nonMonotoneF]
    rw [nonMonotone_congr g _ _ (h.sub fun n hn => by simp [formNames, hn]) (h'.sub fun n hn => by simp [formNames, hn]),
      nonMonotone_congr k _ _ (h.sub fun n hn => by simp [formNames, hn]) (h'.sub fun n hn => by simp [formNames, hn])]
  | .and _ gs, a, b, a', b', i, j, h, h' | .or _ gs, a, b, a', b', i, j, h, h' => by
    simp only [EF.nonMonotoneF]
    rw [nonMonotoneL_congr gs i j (h.sub fun n hn => by simpa [formNames] using hn) (h'.sub fun n hn => by simpa [formNames] using hn)]

theorem nonMonotoneL_congr : ∀ (fs : List TF) {a b a' b' : SMap} (i j : List String), Same (fNamesL fs) a b → Same (fNamesL fs) a' b' →
    EF.nonMonotoneL a a' i j fs = EF.nonMonotoneL b b' i j fs
  | [], _, _, _, _, _, _, _, _ => by simp only [EF.nonMonotoneL]
  | f :: fs, a, b, a', b', i, j, h, h' => by
    simp only [EF.nonMonotoneL]
    rw [nonMonotone_congr f i j (h.sub fun n hn => by simp [fNamesL, hn]) (h'.sub fun n hn => by simp [fNamesL, hn]),
      nonMonotoneL_congr fs i j (h.sub fun n hn => by simp [fNamesL, hn]) (h'.sub fun n hn => by simp [fNamesL, hn])]
end

/-! ### The two maps -/

/-- The names a let writes, and those its bodies read. -/
def keys (d : TLet) : List String :=
  d.name :: (d.name ++ "_pos") :: (match d.bodyNeg with | some _ => [d.name ++ "_neg"] | none => [])
def reads (d : TLet) : List String :=
  fNames d.bodyPos ++ (match d.bodyNeg with | some b => fNames b | none => [])

theorem predLocal : Local (fun (s : SMap) k => s[k]?) predStep keys reads where
  other s d k hk := by
    simp only [keys, List.mem_cons, not_or] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    unfold predStep
    cases hb : d.bodyNeg with
    | none => simp [Std.HashMap.getElem?_insert, Ne.symm h1, Ne.symm h2]
    | some b => rw [hb] at h3; simp at h3; simp [Std.HashMap.getElem?_insert, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  own s s' d h k hk := by
    have hp := predicates_congr d.bodyPos (a := s) (b := s') fun n hn => h n (by simp [reads, hn])
    unfold predStep
    cases hb : d.bodyNeg with
    | none =>
      simp only [keys, hb, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> simp only [Std.HashMap.getElem?_insert, hp, beq_self_eq_true, if_true]
    | some b =>
      have hs : Same (fNames b) s s' := fun n hn => h n (by simp [reads, hb, hn])
      simp only [keys, hb, List.mem_cons, List.not_mem_nil, or_false] at hk
      dsimp only
      rw [hp, predicates_congr b ((hs.insert _ _).insert _ _)]
      rcases hk with rfl | rfl | rfl <;> simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, if_true]

theorem monLocal : Local (fun (s : SMap × SMap) k => (s.1[k]?, s.2[k]?)) EF.monStep keys reads where
  other s d k hk := by
    simp only [keys, List.mem_cons, not_or] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    cases hb : d.bodyNeg with
    | none => simp [EF.monStep, hb, Std.HashMap.getElem?_insert, Ne.symm h1, Ne.symm h2]
    | some b => rw [hb] at h3; simp at h3; simp [EF.monStep, hb, Std.HashMap.getElem?_insert, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  own s s' d h k hk := by
    have h1 : Same (reads d) s.1 s'.1 := fun n hn => congrArg Prod.fst (h n hn)
    have h2 : Same (reads d) s.2 s'.2 := fun n hn => congrArg Prod.snd (h n hn)
    have hp := nonMonotone_congr d.bodyPos [] [] (h1.sub fun n hn => by simp [reads, hn]) (h2.sub fun n hn => by simp [reads, hn])
    cases hb : d.bodyNeg with
    | none =>
      simp only [keys, hb, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> simp only [EF.monStep, hb, Std.HashMap.getElem?_insert, hp, beq_self_eq_true, if_true]
    | some b =>
      have s1 : Same (fNames b) s.1 s'.1 := h1.sub fun n hn => by simp [reads, hb, hn]
      have s2 : Same (fNames b) s.2 s'.2 := h2.sub fun n hn => by simp [reads, hb, hn]
      simp only [keys, hb, List.mem_cons, List.not_mem_nil, or_false] at hk
      simp only [EF.monStep, hb]
      rw [hp, nonMonotone_congr b [] [] ((s1.insert _ _).insert _ _) ((s2.insert _ _).insert _ _)]
      rcases hk with rfl | rfl | rfl <;> simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, if_true]

theorem smapEq_of {x y : SMap} (h : ∀ k : String, x[k]? = y[k]?) : smapEq x y = true := by
  have hs := (Std.HashMap.Equiv.of_forall_getElem?_eq h).size_eq
  unfold smapEq
  rw [hs, Std.HashMap.fold_eq_foldl_toList]
  have : ∀ (l : List (String × List String)), (∀ p ∈ l, y[p.1]? = some p.2) →
      l.foldl (fun b p => b && y.get? p.1 == some p.2) true = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro hl
      have hp : y.get? p.1 = some p.2 := hl p (List.mem_cons_self ..)
      rw [List.foldl_cons, hp]; simpa using ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  rw [this _ fun p hp => by rw [← h]; exact Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hp]
  simp

/-- The lets of `m` in an order in which each reads only names of lets before it, and no two write one name. -/
structure InOrder (m : AMap TLet) (ds : List TLet) : Prop where
  perm : ds.Perm (m.map (·.2))
  apart : ds.Pairwise fun a b => ∀ k ∈ keys a, k ∉ keys b
  own : ∀ d ∈ ds, ∀ n ∈ reads d, n ∉ keys d
  before : ds.Pairwise fun a b => ∀ n ∈ reads a, n ∉ keys b

/-- **No circle**: with `m.length` rounds after the first, `rounds` ends. -/
theorem InOrder.rounds {m : AMap TLet} {ds : List TLet} (h : InOrder m ds) {σ γ : Type} {get : σ → String → γ} {up : σ → TLet → σ}
    (H : Local get up keys reads) {same : σ → σ → Bool} (hs : ∀ s s', (∀ k, get s k = get s' k) → same s s' = true) (s0 : σ) :
    let l := (m.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)
    ∃ y, Enf.rounds same (l.foldl up) l.length s0 = some y := by
  intro l
  have hp : l.Perm ds := ((List.mergeSort_perm m _).map _).trans h.perm.symm
  have hap : l.Pairwise fun a b => ∀ k ∈ keys a, k ∉ keys b :=
    (hp.pairwise_iff (R := fun a b => ∀ k ∈ keys a, k ∉ keys b) fun h k hk hk' => h k hk' hk).2 h.apart
  -- the rank of a let: its place in `ds`
  let rk : TLet → Nat := fun d => ds.findIdx fun e => e.name == d.name
  have hk0 : ∀ d : TLet, d.name ∈ keys d := fun d => by simp [keys]
  have hrki : ∀ i (hi : i < ds.length), rk ds[i] = i := fun i hi => by
    refine (List.findIdx_eq hi).2 ⟨by simp, fun j hj => ?_⟩
    have := List.pairwise_iff_getElem.1 h.apart j i (by omega) hi hj
    simp only [beq_eq_false_iff_ne]
    exact fun e => this _ (hk0 _) (e ▸ hk0 _)
  refine rounds_some H hap rk (fun a ha n hn b hb hnb => ?_) (fun a ha => ?_) hs s0
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hp.subset ha)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hp.subset hb)
    rw [hrki i hi, hrki j hj]
    rcases Nat.lt_trichotomy j i with hji | rfl | hij
    · exact hji
    · exact absurd hnb (h.own _ (List.getElem_mem hi) n hn)
    · exact absurd hnb (List.pairwise_iff_getElem.1 h.before i j hi hj hij n hn)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hp.subset ha)
    rw [hrki i hi, hp.length_eq]; exact hi

/-- **`predMap` has no circle** if each let reads only lets before it. -/
theorem predMap_ok {m : AMap TLet} {ds : List TLet} (h : InOrder m ds) : ∃ x, predMap m = .ok x := by
  obtain ⟨y, hy⟩ := h.rounds predLocal (same := smapEq) (fun _ _ e => smapEq_of e) {}
  exact ⟨y, by unfold predMap; dsimp only at hy ⊢; rw [hy]; rfl⟩

/-- **`monMaps` has no circle** if each let reads only lets before it. -/
theorem monMaps_ok {m : AMap TLet} {ds : List TLet} (h : InOrder m ds) : ∃ x, EF.monMaps m = .ok x := by
  obtain ⟨y, hy⟩ := h.rounds monLocal (same := fun x y => smapEq x.1 y.1 && smapEq x.2 y.2) (fun _ _ e => by
    simp only [Prod.mk.injEq] at e
    rw [smapEq_of fun k => (e k).1, smapEq_of fun k => (e k).2]; rfl) ({}, {})
  exact ⟨y, by unfold EF.monMaps; dsimp only at hy ⊢; rw [hy]; rfl⟩

end EnfflashVerified.Rounds
