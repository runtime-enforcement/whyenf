/-
  **What `compileLets` gives** (D4): the clauses of each LET, and that `findLetClauses` can only find the solution whose tag the types allow.
-/
import Proof.New.Typing.PlainLet
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf EnfflashVerified.LetMapOrder EnfflashVerified.LoadProof
namespace GuardKeep

/-- The tag of the solution `i` of the LET `n` (`k`: `#cau` or `#sup`). -/
def tg (n k : String) (i : Nat) : String := s!"{n ++ k}{i}"
def kd : Bool → String
  | true => "#cau"
  | false => "#sup"
def et : Bool → Enftype
  | true => Enftype.cau
  | false => Enftype.sup

theorem cut_hash : ∀ {a a' b b' : List Char}, '#' ∉ a → '#' ∉ a' → a ++ '#' :: b = a' ++ '#' :: b' → a = a' ∧ b = b'
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], c :: a', _, _, _, h2, h => (h2 (by rw [← (List.cons.inj h).1]; exact .head _)).elim
  | c :: a, [], _, _, h1, _, h => (h1 (by rw [(List.cons.inj h).1]; exact .head _)).elim
  | c :: a, c' :: a', _, _, h1, h2, h => by
    obtain ⟨e1, e2⟩ := List.cons.inj h
    obtain ⟨e3, e4⟩ := cut_hash (fun h => h1 (.tail _ h)) (fun h => h2 (.tail _ h)) e2
    exact ⟨by rw [e1, e3], e4⟩
def kc : Bool → List Char
  | true => ['c', 'a', 'u']
  | false => ['s', 'u', 'p']
theorem tg_list (n : String) (k : Bool) (i : Nat) : (tg n (kd k) i).toList = n.toList ++ '#' :: (kc k ++ (toString i).toList) := by
  have : tg n (kd k) i = n ++ kd k ++ toString i := by unfold tg; simp [toString]
  rw [this, String.toList_append, String.toList_append, List.append_assoc]
  cases k <;> rfl
theorem tg_hash (n : String) (k : Bool) (i : Nat) : '#' ∈ (tg n (kd k) i).toList := by rw [tg_list]; simp
theorem held_hash (j : Nat) : '#' ∉ (heldName j).toList := by
  have : heldName j = "Held" ++ toString j := by unfold heldName; simp [toString]
  rw [this, String.toList_append, List.mem_append]
  rintro (h | h)
  · revert h; decide
  · have := digits j _ h; revert this; decide
theorem tg_inj {n n' : String} {k k' : Bool} {i i' : Nat} (h : '#' ∉ n.toList) (h' : '#' ∉ n'.toList) (e : tg n (kd k) i = tg n' (kd k') i') :
    n = n' ∧ k = k' ∧ i = i' := by
  have e := congrArg String.toList e
  rw [tg_list, tg_list] at e
  obtain ⟨e1, e2⟩ := cut_hash h h' e
  have hk : k = k' ∧ (toString i).toList = (toString i').toList := by
    cases k <;> cases k' <;> simp_all [kc]
  exact ⟨String.toList_inj.1 e1, hk.1, Nat.repr_inj.1 (String.toList_inj.1 hk.2)⟩

/-! ## Tags -/
open Sat (Plain PlainL lv lvL Ans Fits Ge)

theorem tag_get {n : String} {ss : List Sol} {j : Nat} {s : Sol} (h : (tagOptions n ss)[j]? = some s) :
    ∃ s0, ss[j]? = some s0 ∧ s.1 = s0.1 ∧ s.2.2 = s0.2.2 ∧
      ((ss.length ≤ 1 ∧ s = s0) ∨ s.2.1 = Constr.acSimplify (.conj [s0.2.1, .geq s!"{n}{j}" Enftype.obs])) := by
  unfold tagOptions at h
  split at h
  · exact ⟨s, h, rfl, rfl, .inl ⟨by simp, rfl⟩⟩
  · exact ⟨s, h, rfl, rfl, .inl ⟨by simp, rfl⟩⟩
  · rw [List.getElem?_map] at h
    obtain ⟨⟨s0, i⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h2, h3⟩ := List.getElem?_zip_eq_some.1 h1
    obtain ⟨h4, h5⟩ := List.getElem?_eq_some_iff.1 h3
    have : i = j := by simpa using h5.symm
    subst this
    exact ⟨s0, h2, rfl, rfl, .inr rfl⟩

theorem tag_put {n : String} {ss : List Sol} {j : Nat} {s0 : Sol} (h : ss[j]? = some s0) :
    ∃ s, (tagOptions n ss)[j]? = some s ∧ s.1 = s0.1 ∧ s.2.2 = s0.2.2 := by
  have hl : (tagOptions n ss).length = ss.length := by unfold tagOptions; split <;> simp
  have hj := (List.getElem?_eq_some_iff.1 h).1
  have h1 : (tagOptions n ss)[j]? = some ((tagOptions n ss)[j]'(by rw [hl]; exact hj)) := List.getElem?_eq_getElem _
  obtain ⟨s1, h2, h3, h4, -⟩ := tag_get h1
  rw [h] at h2; cases h2
  exact ⟨_, h1, h3, h4⟩

/-- **The solution that is found is the one whose tag `v` allows.** -/
theorem found_one (hb : Sat.EtEq) {v : String → Enftype} {m : BMap} {L : List Sat.Lv} (h : Ans m L) (hf : Fits v m) {n : String} {ss : List Sol}
    (hp : PlainAll.PS ss) {i : Nat} (hv : ∀ j : Nat, Ge (v s!"{n}{j}") Enftype.obs → j = i) {s s' : Sol} (hi : (tagOptions n ss)[i]? = some s')
    (hs : (tagOptions n ss).find? (fun (s : Sol) => (Constr.solve (Constr.acSimplify s.2.1)).any (entails m)) = some s) : s = s' := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hs)
  have ha := List.find?_some hs
  suffices j = i by subst this; rw [hi] at hj; exact (Option.some.inj hj).symm
  obtain ⟨s0, h1, -, -, h2⟩ := tag_get hj
  obtain ⟨s1, h3, -⟩ := tag_get hi
  have b1 := (List.getElem?_eq_some_iff.1 h1).1
  have b2 := (List.getElem?_eq_some_iff.1 h3).1
  rcases h2 with ⟨h2, -⟩ | h2
  · omega
  · refine hv j ?_
    have hP : Plain (.conj [s0.2.1, .geq s!"{n}{j}" Enftype.obs]) := by
      simp only [Plain, PlainL, and_true]; exact hp _ (List.mem_of_getElem? h1)
    have hn : Constr.acSimplify (.conj [s0.2.1, .geq s!"{n}{j}" Enftype.obs]) ≠ .FF := fun e => by
      rw [← h2] at e
      simp only [e] at ha
      simp [Constr.acSimplify, Constr.solve] at ha
    refine Sat.found_lower hb h hf (c := s.2.1) (by rw [h2]; exact Sat.simp_plain _ hP) ha (k := s!"{n}{j}") ?_
    rw [h2]
    exact (Sat.simp_lvF hb _ hP hn _).2 (by simp [lv, lvL])

/-! ## `compileLets` -/

theorem find_got {M : LetMap} {m : BMap} {e : String} {cau : Bool} {cs : List Clause} {d : Option Deriv} (h : findLetClauses M m e cau = some (cs, d)) :
    (cs = [] ∧ d = none ∧ (M.find e = none ∨ m.find e = none)) ∨ ∃ D sols s, M.find e = some D ∧ (if cau then D.cauSols else D.supSols) = .possible sols ∧
      sols.find? (fun (s : Sol) => (Constr.solve (Constr.acSimplify s.2.1)).any (entails m)) = some s ∧ cs = s.1 ∧ d = some s.2.2 := by
  unfold findLetClauses at h
  cases hD : M.find e with
  | none => rw [hD] at h; cases h; exact .inl ⟨rfl, rfl, .inl rfl⟩
  | some D =>
    rw [hD] at h
    dsimp only at h
    split at h
    · cases hw : (if cau then D.cauSols else D.supSols) with
      | impossible _ => rw [hw] at h; cases h
      | possible sols =>
        rw [hw] at h
        dsimp only at h
        cases hs : sols.find? (fun (s : Sol) => (Constr.solve (Constr.acSimplify s.2.1)).any (entails m)) with
        | none => rw [hs] at h; cases h
        | some s => rw [hs] at h; cases h; exact .inr ⟨D, sols, s, rfl, hw, hs, rfl, rfl⟩
    · rename_i hn
      cases h; exact .inl ⟨rfl, rfl, .inr (by simpa using hn)⟩

theorem optM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {bs}, l.mapM f = some bs → ∀ b ∈ bs, ∃ a ∈ l, f a = some b := by
  intro l bs h b hb
  have := Sat.optM_of h
  clear h
  induction this with
  | nil => cases hb
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, .head _, h1⟩
    · obtain ⟨a, ha, h2⟩ := ih hb; exact ⟨a, .tail _ ha, h2⟩

/-- The clauses `cl` of the LET `n`, with their derivation, for the answer `m`. -/
def GotL (M : LetMap) (m : BMap) (rec : List (String × LetRecipe)) (n : String) (tl : TLet) : Prop :=
  (m.find n = none → tl.clauses = [] ∧ tl.checks = []) ∧
  ∀ cau, m.find n = some ⟨some (et cau), some (et cau)⟩ → ∃ cs d, findLetClauses M m n cau = some (cs, d) ∧ tl.clauses = cs ∧ tl.checks = letCheck rec n cau d

theorem omap {α β : Type} {x : Option α} {g : α → β} {p : β} (h : (Except.ok (x.map g) : Except String (Option β)) = .ok (some p)) : ∃ a, x = some a ∧ p = g a := by
  cases x with
  | none => cases h
  | some a => cases h; exact ⟨a, rfl, rfl⟩

theorem out_spec {M : LetMap} {m : BMap} {rec : List (String × LetRecipe)} {out : AMap TLet} (h : compileLets M m rec = .ok (some out)) :
    ∀ p ∈ out, ∃ q ∈ M, p.1 = q.1 ∧ p.2.name = q.2.name ∧ p.2.args = q.2.args ∧ GotL M m rec q.2.name p.2 := by
  intro p hp
  unfold compileLets at h
  obtain ⟨os, h1, h2⟩ := except_bind_ok h
  have h2 : os.mapM id = some out := Except.ok.inj h2
  obtain ⟨o, ho, rfl⟩ := optM_mem h2 p hp
  refine PlainAll.mapM_all (P := fun o : Option (String × TLet) => ∀ p, o = some p → ∃ q ∈ M, p.1 = q.1 ∧ p.2.name = q.2.name ∧ p.2.args = q.2.args ∧ GotL M m rec q.2.name p.2)
    (fun q hq o' ho' p hpe => ?_) h1 _ ho p rfl
  clear h h1 h2
  obtain ⟨k, le⟩ := q
  subst hpe
  have hp0 := ho'
  clear ho'
  dsimp only at hp0
  have hnone : m.find le.name = none → ∀ cau, findLetClauses M m le.name cau = some ([], none) := fun e cau => by
    unfold findLetClauses; rw [e]; cases M.find le.name <;> rfl
  have hc : ∀ x cl, (Option.map (fun (x : List Clause × Option Deriv) => (x.1, letCheck rec le.name cl x.2)) (findLetClauses M m le.name cl)) = some x →
      ∃ cs d, findLetClauses M m le.name cl = some (cs, d) ∧ x.1 = cs ∧ x.2 = letCheck rec le.name cl d := fun x cl h => by
    obtain ⟨⟨cs, d⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨cs, d, h1, rfl, rfl⟩
  cases e : m.find le.name with
  | none =>
    rw [e, hnone e, hnone e] at hp0
    refine ⟨_, hq, ?_⟩
    cases hty : le.enftype with
    | none =>
      rw [hty] at hp0
      cases hp0
      refine ⟨rfl, rfl, rfl, ?_⟩
      unfold GotL
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun cau h => by rw [e] at h; cases h⟩
    | some t =>
      rw [hty] at hp0
      obtain ⟨⟨cl, ck⟩, h3, rfl⟩ := omap hp0
      have : cl = [] ∧ ck = [] := by
        cases a : t.isCausable <;> cases b : t.isSuppressable <;> simp only [a, b] at h3 <;> cases h3 <;> exact ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, ?_⟩
      unfold GotL
      exact ⟨fun _ => this, fun cau h => by rw [e] at h; cases h⟩
  | some b =>
    rw [e] at hp0
    refine ⟨_, hq, ?_⟩
    obtain ⟨t, h1, h2⟩ := except_bind_ok hp0
    obtain ⟨⟨cl, ck⟩, h3, rfl⟩ := omap h2
    refine ⟨rfl, rfl, rfl, ?_⟩
    unfold GotL
    refine ⟨fun h => (by rw [e] at h; cases h), fun cau h => ?_⟩
    rw [e] at h
    cases h
    have ht : t = et cau := by cases cau <;> · cases h1; rfl
    subst ht
    cases cau
    · exact hc _ false h3
    · exact hc _ true h3
end GuardKeep
