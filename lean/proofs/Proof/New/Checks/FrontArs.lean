import Proof.New.NoCircle
import Proof.New.Checks.PullArs

/-! # The front end's passes keep the lets' numbers of parameters -/
set_option linter.unusedSectionVars false
namespace EnfflashVerified.Checks
open Efc EnfflashVerified.EnfNames FrontNames

variable {ν : Type} [VarLike ν]

mutual
theorem mem_lArs {ι : Type} : ∀ (f : F ν ι) (p : String × ℕ), (p.1, Occ.binds p.2) ∈ lArs f ↔ p ∈ F.letArs f
  | .mk f _, p => by rw [lArs, F.letArs]; exact mem_aForm f p
theorem mem_aForm {ι : Type} : ∀ (f : Form ν ι) (p : String × ℕ), (p.1, Occ.binds p.2) ∈ aForm f ↔ p ∈ Form.letArs f
  | .TT, p | .FF, p | .eqConst .., p | .pred .., p => by simp [aForm, Form.letArs]
  | .pred' _ _ f, p => by simp [aForm, Form.letArs, mem_lArs f p]
  | .flet _ _ _ f g, p | .flet' _ _ _ f g, p => by simp [aForm, Form.letArs, mem_lArs f p, mem_lArs g p, Prod.ext_iff]
  | .agg _ _ _ _ f, p | .top _ _ _ _ f, p | .neg f, p | .exists _ f, p | .forall _ f, p | .prev _ f, p | .next _ f, p
  | .once _ f, p | .eventually _ f, p | .historically _ f, p | .always _ f, p | .type f _, p | .label _ f, p => by
    simp only [aForm, Form.letArs]; exact mem_lArs f p
  | .and _ fs, p | .or _ fs, p => by simp only [aForm, Form.letArs]; exact mem_lArsL fs p
  | .imp _ f g, p | .since _ _ f g, p | .until _ _ f g, p => by simp [aForm, Form.letArs, mem_lArs f p, mem_lArs g p]
theorem mem_lArsL {ι : Type} : ∀ (fs : List (F ν ι)) (p : String × ℕ), (p.1, Occ.binds p.2) ∈ lArsL fs ↔ p ∈ F.letArsL fs
  | [], p => by simp [lArsL, F.letArsL]
  | f :: fs, p => by simp [lArsL, F.letArsL, mem_lArs f p, mem_lArsL fs p]
end

/-- The lets are, with their numbers of parameters, among `L`. -/
def InL (L : List (String × ℕ)) (r : String) : Occ → Prop
  | .binds n => (r, n) ∈ L
  | .use _ | .prime _ => True

theorem inL_iff {L : List (String × ℕ)} {f : G ν} : (∀ p ∈ F.letArs f, p ∈ L) ↔ HasA (fun _ => True) (InL L) f := by
  constructor
  · refine fun h => ⟨fun _ _ => trivial, fun ⟨r, o⟩ hp => ?_⟩
    cases o with
    | use _ | prime _ => trivial
    | binds n => exact h _ ((mem_lArs f (r, n)).1 hp)
  · exact fun h p hp => h.2 _ ((mem_lArs f p).2 hp)

/-- **From the drop of dead parameters on, no pass adds an occurrence of a name** (`drop = false`), but instances of the uses. -/
theorem later_names {A : String → Occ → Prop} (hA : ∀ r n k, A r (.binds n) → A r (.use k) → A r (.prime k)) {fs : Bool} {f4 f5 : G ν}
    (h5 : unrollLet true [] (vsimp false f4) false = .ok f5) (h : HasA (fun _ => True) A f4) :
    HasA (fun _ => True) A (fixIf fs (simpIf false (pushQ false f5))) ∧ HasA (fun _ => True) A (F.inl (fixIf fs (simpIf false (pushQ false f5)))) := by
  have a5 := ulA hA true false _ [] (apA _ (cfA [] _ h)) (fun _ _ e => by cases e) _ h5
  have a6 : HasA (fun _ => True) A (fixIf fs (simpIf false (pushQ false f5))) := by
    have : HasA (fun _ => True) A (simpIf false (pushQ false f5)) := piA _ (pqA _ _ _ le_rfl a5)
    unfold fixIf; split
    · exact fsPA _ this
    · exact this
  exact ⟨a6, ilA _ a6⟩

/-- **From the drop of dead parameters on, no pass changes a let's number of parameters** (`drop = false`). -/
theorem later_ars {fs : Bool} {f4 f5 : G ν} (h5 : unrollLet true [] (vsimp false f4) false = .ok f5) :
    (∀ p ∈ F.letArs (fixIf fs (simpIf false (pushQ false f5))), p ∈ F.letArs f4) ∧
      ∀ p ∈ F.letArs (F.inl (fixIf fs (simpIf false (pushQ false f5)))), p ∈ F.letArs f4 := by
  have h := later_names (fun _ _ _ _ _ => trivial) (fs := fs) h5 (inL_iff.1 fun _ h => h)
  exact ⟨inL_iff.2 h.1, inL_iff.2 h.2⟩

mutual
/-- `dropDeadRen` keeps a let as it is, or gives it a name with `_dd` and fewer parameters. -/
theorem dd_ars : ∀ (f : G ν) (al : AMap (String × List Bool)), ∀ p ∈ F.letArs (dropDeadRen al f),
    p ∈ F.letArs f ∨ ∃ r ∈ F.letNames f, p.1 = ddName r
  | .mk f u, al, p, h => by
    unfold dropDeadRen at h
    cases f with
    | TT | FF | eqConst | pred' | flet' => exact .inl (by simpa only [F.letArs, Form.letArs] using h)
    | pred r ts =>
      refine absurd h ?_
      simp only [F.letArs]
      split <;> simp [Form.letArs]
    | flet r e vs g k =>
      have K : ∀ keep : List Bool, p ∈ Form.letArs (if keep.all id = true
          then Form.flet r e vs (dropDeadRen al g) (dropDeadRen (al.set r (r, keep)) k)
          else Form.flet (ddName r) e (keepOnly keep vs) (dropDeadRen al g) (dropDeadRen (al.set r (ddName r, keep)) k)) →
          p ∈ Form.letArs (.flet r e vs g k) ∨ ∃ r' ∈ Form.letNames (.flet r e vs g k), p.1 = ddName r' := by
        intro keep h
        simp only [Form.letNames]
        split at h <;> simp only [Form.letArs, List.mem_cons, List.mem_append] at h ⊢
        · rcases h with h | h | h
          · exact .inl (.inl h)
          · exact (dd_ars g _ p h).imp (fun h => .inr (.inl h)) fun ⟨r, hr, e⟩ => ⟨r, .inr (.inl hr), e⟩
          · exact (dd_ars k _ p h).imp (fun h => .inr (.inr h)) fun ⟨r, hr, e⟩ => ⟨r, .inr (.inr hr), e⟩
        · rcases h with h | h | h
          · exact .inr ⟨r, .inl rfl, by rw [h]⟩
          · exact (dd_ars g _ p h).imp (fun h => .inr (.inl h)) fun ⟨r, hr, e⟩ => ⟨r, .inr (.inl hr), e⟩
          · exact (dd_ars k _ p h).imp (fun h => .inr (.inr h)) fun ⟨r, hr, e⟩ => ⟨r, .inr (.inr hr), e⟩
      simp only [F.letArs, F.letNames] at h ⊢
      exact K _ h
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g => exact dd_ars g al p h
    | and _ fs | or _ fs => exact dd_arsL fs al p h
    | imp _ g k | since _ _ g k | «until» _ _ g k =>
      simp only [F.letArs, F.letNames, Form.letNames, Form.letArs, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (dd_ars g _ p h).imp .inl fun ⟨r, hr, e⟩ => ⟨r, .inl hr, e⟩
      · exact (dd_ars k _ p h).imp .inr fun ⟨r, hr, e⟩ => ⟨r, .inr hr, e⟩
theorem dd_arsL : ∀ (fs : List (G ν)) (al : AMap (String × List Bool)), ∀ p ∈ F.letArsL (dropDeadRenL al fs),
    p ∈ F.letArsL fs ∨ ∃ r ∈ F.letNamesL fs, p.1 = ddName r
  | [], _, p, h => by unfold dropDeadRenL at h; exact .inl h
  | f :: fs, al, p, h => by
    unfold dropDeadRenL at h
    simp only [F.letArsL, F.letNamesL, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (dd_ars f _ p h).imp .inl fun ⟨r, hr, e⟩ => ⟨r, .inl hr, e⟩
    · exact (dd_arsL fs _ p h).imp .inr fun ⟨r, hr, e⟩ => ⟨r, .inr hr, e⟩
end

mutual
/-- `spec` and `erase` keep the lets, but for those that `pred'` applies. -/
theorem spec_ars : ∀ (f : TyFormula), ∀ p ∈ F.letArs (F.spec (erase f)), p ∈ F.letArs f
  | .mk f u, p, h => spec_arsF f p (by simpa only [erase, F.mapV, F.spec, F.letArs] using h)
theorem spec_arsF : ∀ (f : Form TVar Unit), ∀ p ∈ Form.letArs (Form.spec (Form.mapV Prod.fst f)), p ∈ Form.letArs f
  | .TT, p, h | .FF, p, h | .eqConst .., p, h | .pred .., p, h | .pred' _ _ _, p, h => by simp [Form.mapV, Form.spec, Form.letArs] at h
  | .flet _ _ _ f g, p, h | .flet' _ _ _ f g, p, h => by
    simp only [Form.mapV, Form.spec, Form.letArs, List.mem_cons, List.mem_append, List.length_map] at h ⊢
    exact h.imp_right (Or.imp (spec_ars f p) (spec_ars g p))
  | .agg _ _ _ _ f, p, h | .top _ _ _ _ f, p, h | .neg f, p, h | .exists _ f, p, h | .forall _ f, p, h | .prev _ f, p, h | .next _ f, p, h
  | .once _ f, p, h | .eventually _ f, p, h | .historically _ f, p, h | .always _ f, p, h | .type f _, p, h | .label _ f, p, h => spec_ars f p h
  | .and _ fs, p, h | .or _ fs, p, h => spec_arsL fs p h
  | .imp _ f g, p, h | .since _ _ f g, p, h | .until _ _ f g, p, h => by
    simp only [Form.mapV, Form.spec, Form.letArs, List.mem_append] at h ⊢
    exact h.imp (spec_ars f p) (spec_ars g p)
theorem spec_arsL : ∀ (fs : List TyFormula), ∀ p ∈ F.letArsL (F.specList (F.mapVList Prod.fst fs)), p ∈ F.letArsL fs
  | [], p, h => h
  | f :: fs, p, h => by
    simp only [F.mapVList, F.specList, F.letArsL, List.mem_append] at h ⊢
    exact h.imp (spec_ars f p) (spec_arsL fs p)
end

/-! ### `convertLets` gives the lets distinct names -/

/-- How many lets have been called `r` so far. -/
def cnt (s : AMap Nat) (r : String) : ℕ := match s.find r with | some k => k + 1 | none => 0
/-- The name of the let `r` number `j`. -/
def nm (r : String) : ℕ → String
  | 0 => r
  | k + 1 => s!"{r}_{k + 1}"

/-- `xs` are names that `convertLets` made of lets in `L` between the states `s` and `s'`. -/
structure Names (L : List String) (s s' : AMap Nat) (xs : List String) : Prop where
  le : ∀ r, cnt s r ≤ cnt s' r
  made : ∀ x ∈ xs, ∃ r ∈ L, ∃ j, cnt s r ≤ j ∧ j < cnt s' r ∧ x = nm r j
  nodup : xs.Nodup

/-- The names made of the lets of `L` are distinct. -/
def Inj (L : List String) : Prop := ∀ r ∈ L, ∀ r' ∈ L, ∀ j j', nm r j = nm r' j' → r = r' ∧ j = j'

theorem Names.nil {L : List String} {s : AMap Nat} : Names L s s [] := ⟨fun _ => le_rfl, by simp, by simp⟩
theorem Names.seq {L : List String} (hi : Inj L) {s s1 s2 : AMap Nat} {xs ys : List String} (h1 : Names L s s1 xs) (h2 : Names L s1 s2 ys) :
    Names L s s2 (xs ++ ys) where
  le r := (h1.le r).trans (h2.le r)
  made x hx := by
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨r, hr, j, a, b, e⟩ := h1.made x h; exact ⟨r, hr, j, a, b.trans_le (h2.le r), e⟩
    · obtain ⟨r, hr, j, a, b, e⟩ := h2.made x h; exact ⟨r, hr, j, (h1.le r).trans a, b, e⟩
  nodup := List.nodup_append.2 ⟨h1.nodup, h2.nodup, fun x hx y hy e => by
    subst e
    obtain ⟨r, hr, j, a, b, e⟩ := h1.made x hx
    obtain ⟨r', hr', j', a', b', e'⟩ := h2.made x hy
    obtain ⟨rfl, rfl⟩ := hi r hr r' hr' j j' (e.symm.trans e')
    omega⟩
theorem Names.swap {L : List String} {s s' : AMap Nat} {xs ys : List String} (h : Names L s s' (xs ++ ys)) : Names L s s' (ys ++ xs) :=
  ⟨h.le, fun x hx => h.made x (by simp only [List.mem_append] at hx ⊢; exact hx.symm), (List.perm_append_comm.nodup_iff).1 h.nodup⟩

theorem fresh_names {L : List String} {r : String} (hr : r ∈ L) (s : AMap Nat) :
    Names L s (s.set r (match s.find r with | some k => (s!"{r}_{k + 1}", k + 1) | none => (r, 0)).2)
      [(match s.find r with | some k => (s!"{r}_{k + 1}", k + 1) | none => (r, 0)).1] := by
  have hc : ∀ (k : ℕ) r', cnt (s.set r k) r' = if r = r' then k + 1 else cnt s r' := fun k r' => by
    unfold cnt; rw [Front.amap_find_set]
    by_cases h : r = r' <;> simp [h, eq_comm]
  cases e : s.find r with
  | none =>
    have h0 : cnt s r = 0 := by simp [cnt, e]
    refine ⟨fun r' => ?_, fun x hx => ?_, by simp⟩
    · rw [hc]; dsimp only; split; next h => subst h; omega
      exact le_rfl
    · obtain rfl := List.mem_singleton.1 hx
      exact ⟨_, hr, 0, by omega, by rw [hc]; simp, rfl⟩
  | some k =>
    have h0 : cnt s r = k + 1 := by simp [cnt, e]
    refine ⟨fun r' => ?_, fun x hx => ?_, by simp⟩
    · rw [hc]; dsimp only; split; next h => subst h; omega
      exact le_rfl
    · obtain rfl := List.mem_singleton.1 hx
      exact ⟨_, hr, k + 1, by omega, by rw [hc]; simp, rfl⟩

mutual
theorem cl_names {L : List String} (hi : Inj L) : ∀ (f : G ν) (v : AMap String) (s : AMap Nat), (∀ r ∈ F.letNames f, r ∈ L) →
    Names L s ((convertLets v f) s).2 (F.letNames ((convertLets v f) s).1)
  | .mk f u, v, s, h => by
    unfold convertLets
    cases f with
    | TT | FF | eqConst | pred => exact .nil
    | pred' r ts g => exact cl_names hi g v s h
    | flet r e vs g k | flet' r e vs g k =>
      simp only [F.letNames, Form.letNames, List.mem_cons, List.mem_append] at h
      exact (fresh_names (h r (.inl rfl)) s).seq hi ((cl_names hi g _ _ fun r h' => h r (.inr (.inl h'))).seq hi (cl_names hi k _ _ fun r h' => h r (.inr (.inr h'))))
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g => exact cl_names hi g v s h
    | and _ fs | or _ fs => exact cl_namesL hi fs v s h
    | imp _ g k | since _ _ g k | «until» _ _ g k =>
      simp only [F.letNames, Form.letNames, List.mem_append] at h
      exact (cl_names hi g _ _ fun r h' => h r (.inl h')).seq hi (cl_names hi k _ _ fun r h' => h r (.inr h'))
theorem cl_namesL {L : List String} (hi : Inj L) : ∀ (fs : List (G ν)) (v : AMap String) (s : AMap Nat), (∀ r ∈ F.letNamesL fs, r ∈ L) →
    Names L s ((convertLetsL v fs) s).2 (F.letNamesL ((convertLetsL v fs) s).1)
  | [], v, s, _ => by unfold convertLetsL; exact .nil
  | f :: fs, v, s, h => by
    simp only [F.letNamesL, List.mem_append] at h
    unfold convertLetsL
    exact ((cl_namesL hi fs _ _ fun r h' => h r (.inr h')).seq hi (cl_names hi f _ _ fun r h' => h r (.inl h'))).swap
end

/-- **`convertLets` gives the lets distinct names**, if the names it can make of them are distinct. -/
theorem convertLets_nodup {f : G ν} (hi : Inj (F.letNames f)) : (F.letNames ((convertLets [] f).run' [])).Nodup :=
  (cl_names hi f [] [] fun _ h => h).nodup

#print axioms convertLets_nodup
/-! ### The names of the front end's lets -/

open NoCircle (NamesApart of_ending num_last)
open EF (san isEnding)

theorem nm_of (r : String) (j : ℕ) : Dot r (nm r j) := by
  cases j with
  | zero => exact .inl rfl
  | succ k => exact .inr ⟨k + 1, rfl⟩

/-- A name that is not that of the let `r` with an ending, is not made of `r`. -/
theorem of_apart {r r' : String} (hs : ∀ e, isEnding e.toList = true → san r' ≠ san r ++ e) (h : Of r r') : r' = r := by
  rcases of_ending h "" (by simp [FreshNames.ends]) with h | ⟨t, h1, h2⟩
  · exact h
  · exact absurd (by rwa [String.append_empty] at h1) (hs t h2)

/-- A let of the policy is not another one, nor itself, with an ending. -/
theorem of_let {n0 : ℕ} {f0 : TyFormula} (hA : NamesApart n0 f0) {r r' : String} (hr : r ∈ lNames f0) (hr' : r' ∈ lNames f0) (h : Of r r') :
    r' = r := of_apart (hA.lets r hr r' (lNames_sub f0 _ hr')) h

theorem dot_inj {a b : String} {j k : ℕ} (h : s!"{a}_{j}" = s!"{b}_{k}") : a = b ∧ j = k := by
  have nd : ∀ k : ℕ, '_' ∉ (toString k).toList := fun k h => absurd (LetMapOrder.digits k _ h) (by decide)
  have h1 := congrArg String.toList h
  rw [show s!"{a}_{j}" = a ++ "_" ++ toString j from rfl, show s!"{b}_{k}" = b ++ "_" ++ toString k from rfl] at h1
  simp only [String.toList_append, List.append_assoc] at h1
  have h2 := congrArg List.reverse h1
  simp only [List.reverse_append, List.append_assoc] at h2
  have h2 : (toString j).toList.reverse ++ '_' :: a.toList.reverse = (toString k).toList.reverse ++ '_' :: b.toList.reverse := by simpa using h2
  have cut : ∀ (k : ℕ) (l : List Char), ((toString k).toList.reverse ++ '_' :: l).takeWhile (· != '_') = (toString k).toList.reverse := by
    intro k l
    rw [List.takeWhile_append_of_pos fun c hc => bne_iff_ne.2 fun e => nd k (by rw [← e]; exact List.mem_reverse.1 hc)]
    simp
  have h3 := congrArg (List.takeWhile (· != '_')) h2
  rw [cut, cut] at h3
  rw [h3] at h2
  refine ⟨String.toList_inj.1 (List.reverse_inj.1 (List.cons.inj (List.append_cancel_left h2)).2), ?_⟩
  refine LetOrder.made_inj (a := "Held") (b := "Held") (by simp [EF.stems]) (by simp [EF.stems]) ?_
  exact congrArg ("Held" ++ ·) (String.toList_inj.1 (List.reverse_inj.1 h3))

theorem str_id (r : String) : toString r = r := rfl

/-- **What `convertLets` makes of the policy's lets is distinct.** -/
theorem inj_of {n0 : ℕ} {f0 : TyFormula} (hA : NamesApart n0 f0) {L : List String} (hL : ∀ r ∈ L, r ∈ lNames f0) : Inj L := by
  have len : ∀ (r : String) (k : ℕ), r ≠ s!"{r}_{k}" := fun r k h => by
    have h := congrArg (·.toList.length) h
    simp [String.toList_append, str_id] at h
  intro r hr r' hr' j j' e
  cases j with
  | zero =>
    cases j' with
    | zero => exact ⟨e, rfl⟩
    | succ k =>
      have := of_let hA (hL r' hr') (hL r hr) ⟨_, .inr ⟨k + 1, e⟩, .inl rfl⟩
      subst this; exact absurd e (len _ _)
  | succ j =>
    cases j' with
    | zero =>
      have := of_let hA (hL r hr) (hL r' hr') ⟨_, .inr ⟨j + 1, e.symm⟩, .inl rfl⟩
      subst this; exact absurd e.symm (len _ _)
    | succ k => exact dot_inj e

theorem dd_apart {r r' : String} (hs : ∀ e, isEnding e.toList = true → san r' ≠ san r ++ e) (j : ℕ) : ddName (nm r j) ≠ r' := fun e => by
  have := of_apart hs ⟨_, nm_of r j, .inr e.symm⟩
  subst this
  have h := congrArg (·.toList.length) e
  cases j <;> simp [ddName, nm, String.toList_append, str_id] at h

theorem dd_new {n0 : ℕ} {f0 : TyFormula} (hA : NamesApart n0 f0) {r r' : String} (hr : r ∈ lNames f0) (hr' : r' ∈ lNames f0) (j j' : ℕ) :
    ddName (nm r j) ≠ nm r' j' := by
  cases j' with
  | zero => exact dd_apart (hA.lets r hr r' (lNames_sub f0 _ hr')) j
  | succ k =>
    intro e
    obtain ⟨c, h1, h2⟩ := num_last (k + 1) (r' ++ "_")
    rw [show r' ++ "_" ++ toString (k + 1) = nm r' (k + 1) from rfl, ← e] at h1
    simp [ddName, String.toList_append] at h1
    subst h1; revert h2; decide

/-- Lets with different names have one number of parameters each. -/
theorem one_ar {f : TyFormula} (hf : (F.letNames f).Nodup) {c d : String × ℕ} (hc : c ∈ F.letArs f) (hd : d ∈ F.letArs f) (e : c.1 = d.1) : c.2 = d.2 := by
  rw [Front.letNames_eq] at hf
  rw [List.inj_on_of_nodup_map hf hc hd e]

/-- The formula after `convertLets`. -/
def third (f2 : TyFormula) : TyFormula := (convertLets [] f2).run' []

theorem third_names {n0 : ℕ} {f0 f2 : TyFormula} (hA : NamesApart n0 f0) (h2 : convertVars (pushNegs true f0) = .ok f2) :
    (F.letNames (third f2)).Nodup ∧ ∀ x ∈ F.letNames (third f2), ∃ r ∈ lNames f0, ∃ j, x = nm r j := by
  have a2 : HasN (· ∈ fNames f0) (· ∈ lNames f0) f2 := convertVars_names (gpn true f0 ⟨fun _ h => h, fun _ h => h⟩) h2
  have hL : ∀ r ∈ F.letNames f2, r ∈ lNames f0 := fun r hr => a2.2 r (letNames_sub f2 r hr)
  have := cl_names (inj_of hA hL) f2 [] [] fun _ h => h
  exact ⟨this.nodup, fun x hx => let ⟨r, hr, j, _, _, e⟩ := this.made x hx; ⟨r, hL r hr, j, e⟩⟩

/-- **A name of the front end's lets has one number of parameters**: before the drop of dead parameters and after it. -/
theorem third_one {n0 : ℕ} {f0 f2 : TyFormula} (hA : NamesApart n0 f0) (h2 : convertVars (pushNegs true f0) = .ok f2)
    (hn : (F.letNames (dropDead false (third f2))).Nodup) {c d : String × ℕ}
    (hc : c ∈ F.letArs (third f2) ∨ c ∈ F.letArs (dropDead false (third f2))) (hd : d ∈ F.letArs (third f2) ∨ d ∈ F.letArs (dropDead false (third f2)))
    (e : c.1 = d.1) : c.2 = d.2 := by
  obtain ⟨n3, m3⟩ := third_names hA h2
  have mix : ∀ {c d : String × ℕ}, c ∈ F.letArs (third f2) → d ∈ F.letArs (dropDead false (third f2)) → c.1 = d.1 → c.2 = d.2 := by
    intro c d hc hd e
    rcases dd_ars _ _ d hd with h | ⟨x, hx, h⟩
    · exact one_ar n3 hc h e
    · obtain ⟨r, hr, j, rfl⟩ := m3 x hx
      obtain ⟨r', hr', j', e'⟩ := m3 c.1 (by rw [Front.letNames_eq]; exact List.mem_map_of_mem hc)
      exact absurd (h.symm.trans (e.symm.trans e')) (dd_new hA hr hr' j j')
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact one_ar n3 hc hd e
  · exact mix hc hd e
  · exact (mix hd hc e.symm).symm
  · exact one_ar hn hc hd e

/-- The lets that `frontLets` lists are those before and after the drop. -/
theorem frontLets_sub {f0 f2 : TyFormula} (h2 : convertVars (pushNegs true f0) = .ok f2) {used : List String} {c : String × ℕ}
    (hc : c ∈ frontLets false f0 used) : c ∈ F.letArs (third f2) ∨ c ∈ F.letArs (dropDead false (third f2)) := by
  have go : ∀ fs, c ∈ frontLetsAt fs false f0 used → c ∈ F.letArs (third f2) ∨ c ∈ F.letArs (dropDead false (third f2)) := by
    intro fs hc
    unfold frontLetsAt at hc
    split at hc
    swap; · cases hc
    rename_i v hv
    unfold frontStages at hv
    simp only [h2, Front.ok_bind'] at hv
    obtain ⟨f5, h5, hv⟩ := except_bind_ok hv
    obtain ⟨⟨ls, g⟩, -, hv⟩ := except_bind_ok hv
    cases hv
    simp only [List.mem_append] at hc
    rcases hc with hc | (hc | hc) | hc
    · exact .inr ((later_ars (fs := fs) h5).1 c hc)
    · exact .inl (spec_ars _ c hc)
    · exact .inr (spec_ars _ c hc)
    · exact .inr hc
  rcases List.mem_append.1 hc with h | h <;> exact go _ h

/-- The names of `frontLets` come from lets of the policy. -/
theorem frontLets_of {n0 : ℕ} {f0 f2 : TyFormula} (hA : NamesApart n0 f0) (h2 : convertVars (pushNegs true f0) = .ok f2) {c : String × ℕ}
    (hc : c ∈ F.letArs (third f2) ∨ c ∈ F.letArs (dropDead false (third f2))) : ∃ r ∈ lNames f0, Of r c.1 := by
  obtain ⟨-, m3⟩ := third_names hA h2
  have a : c ∈ F.letArs (third f2) → ∃ r ∈ lNames f0, Of r c.1 := fun h => by
    obtain ⟨r, hr, j, e⟩ := m3 c.1 (by rw [Front.letNames_eq]; exact List.mem_map_of_mem h)
    exact ⟨r, hr, _, nm_of r j, .inl e⟩
  rcases hc with h | h
  · exact a h
  · rcases dd_ars _ _ c h with h | ⟨x, hx, h⟩
    · exact a h
    · obtain ⟨r, hr, j, rfl⟩ := m3 x hx
      exact ⟨r, hr, _, nm_of r j, .inr h⟩

/-- A name that `pullLets` makes is not one of `frontLets`. -/
theorem made_new {f0 : TyFormula} {used : List String} (hu : ∀ x ∈ fNames f0, x ∈ used) {r x : String} (hr : r ∈ lNames f0) (h : Of r x) {n' : ℕ}
    (hm : LetOrder.Made (EF.startAt used) n' x) : False := by
  obtain ⟨st, hs, k, hk, -, e⟩ := hm
  have nu : '_' ∉ x.toList := by
    rw [e, String.toList_append, List.mem_append]
    rintro (h | h)
    · revert h; revert hs; simp only [LetOrder.own, EF.stems]; intro hs
      simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · exact absurd (LetMapOrder.digits k _ h) (by decide)
  have hx : x = r := by
    obtain ⟨y, rfl | ⟨j, rfl⟩, rfl | rfl⟩ := h
    · rfl
    · exact absurd (by simp [ddName, String.toList_append]) nu
    · exact absurd (by rw [show s!"{r}_{j}" = r ++ "_" ++ toString j from rfl]; simp [String.toList_append]) nu
    · exact absurd (by simp [ddName, String.toList_append]) nu
  exact LetOrder.fresh_startAt used _ x ⟨st, hs, k, hk, Nat.lt_succ_self k, e⟩ (hu x (hx ▸ lNames_sub f0 _ hr))

/-- **The names of the lets of the front end, given (`lf.lets`) or on the way (`frontLets`), have one number of parameters each.** -/
theorem front_one {n0 : ℕ} {fs : Bool} {f0 : TyFormula} {sg : Efc.Sig} {lf : LFormula TVar} (hA : NamesApart n0 f0)
    (h : lformulaChecked fs false f0 (sg.usedNames f0) = .ok lf) :
    ∀ c ∈ lf.lets.map (fun d => (d.name, d.args.length)) ++ frontLets false f0 (sg.usedNames f0),
      ∀ d ∈ lf.lets.map (fun d => (d.name, d.args.length)) ++ frontLets false f0 (sg.usedNames f0), c.1 = d.1 → c.2 = d.2 := by
  have hchk : frontChecks fs false f0 (sg.usedNames f0) = .ok () ∧ lformula fs false f0 (sg.usedNames f0) = .ok lf := by
    unfold lformulaChecked at h
    obtain ⟨_, h1, h⟩ := except_bind_ok h
    obtain ⟨l, h2, h⟩ := except_bind_ok h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    cases h; exact ⟨h1, h2⟩
  obtain ⟨-, f2, f5, h2, -, -, -, -, h4, h5, -, -, -, hp⟩ := Front.frontChecks_spec hchk.1
  obtain ⟨-, hpr, -, -, -, ls, g, n', -, hrun, hnd, -, -, -⟩ := Front.pullChecks_spec hp
  obtain ⟨e1, -⟩ := Front.lformula_spec hchk.2 h2 h5 hrun
  have hn4 : (F.letNames (dropDead false (third f2))).Nodup := (h4 rfl).2.2
  have hmap : lf.lets.map (fun d => (d.name, d.args.length)) = ls.map (fun d => (d.name, d.args.length)) := by
    rw [e1, List.map_map]; rfl
  rw [hmap]
  -- a let of the result is one of the front end's or a made one
  have L : ∀ d ∈ ls, (d.name, d.args.length) ∈ F.letArs (dropDead false (third f2)) ∨ ∃ n', LetOrder.Made (EF.startAt (sg.usedNames f0 ++ fNames (F.inl (fixIf fs (simpIf false (pushQ false f5)))))) n' d.name :=
    fun d hd => ((pullRun_ars hrun hpr).1 d hd).imp_left ((later_ars (fs := fs) h5).2 _)
  have apart : ∀ {c : String × ℕ} {d}, d ∈ ls → c ∈ F.letArs (third f2) ∨ c ∈ F.letArs (dropDead false (third f2)) → c.1 = d.name → c.2 = d.args.length := by
    intro c d hd hc e
    rcases L d hd with h | ⟨n', h⟩
    · exact third_one hA h2 hn4 hc (.inr h) e
    · obtain ⟨r, hr, ho⟩ := frontLets_of hA h2 hc
      exact (made_new (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx)) hr ho (e ▸ h)).elim
  intro c hc d hd e
  rcases List.mem_append.1 hc with hc | hc <;> rcases List.mem_append.1 hd with hd | hd
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
    rw [List.inj_on_of_nodup_map hnd ha hb e]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact (apart ha (frontLets_sub h2 hd) e.symm).symm
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
    exact apart hb (frontLets_sub h2 hc) e
  · exact third_one hA h2 hn4 (frontLets_sub h2 hc) (frontLets_sub h2 hd) e

/-- What `frontLets` lists is among the names that `frontNames` lists. -/
theorem frontLets_names {f0 : TyFormula} {used : List String} {c : String × ℕ} (hc : c ∈ frontLets false f0 used) :
    c.1 ∈ (frontNames false f0 used).2 := by
  have go : ∀ fs, c ∈ frontLetsAt fs false f0 used → c.1 ∈ (frontNamesAt fs false f0 used).2 := by
    intro fs hc
    unfold frontLetsAt at hc
    unfold frontNamesAt
    split at hc
    swap; · cases hc
    rename_i v hv
    simp only [hv, Front.mem_nubSort]
    unfold frontStages at hv
    obtain ⟨f2, -, hv⟩ := except_bind_ok hv
    obtain ⟨f5, -, hv⟩ := except_bind_ok hv
    obtain ⟨⟨ls, g⟩, -, hv⟩ := except_bind_ok hv
    cases hv
    dsimp only at hc ⊢
    have hc := List.mem_map_of_mem (f := Prod.fst) hc
    simp only [List.map_append, List.mem_append] at hc ⊢
    tauto
  unfold frontNames
  simp only [Front.mem_nubSort, List.mem_append]
  rcases List.mem_append.1 hc with h | h
  · exact .inl (.inl (go _ h))
  · exact .inl (.inr (go _ h))

/-- So are the lets of the result. -/
theorem lets_names {fs : Bool} {f0 : TyFormula} {used : List String} {lf : LFormula TVar} (h : lformula fs false f0 used = .ok lf) :
    ∀ d ∈ lf.lets, d.name ∈ (frontNames false f0 used).2 := by
  intro d hd
  have go : d.name ∈ (frontNamesAt fs false f0 used).2 := by
    unfold lformula at h
    obtain ⟨f2, h2, h⟩ := except_bind_ok h
    obtain ⟨f5, h5, h⟩ := except_bind_ok h
    obtain ⟨⟨ls, g⟩, h6, h⟩ := except_bind_ok h
    cases h
    unfold frontNamesAt frontStages
    simp only [h2, h5, h6, Front.ok_bind', Front.mem_nubSort]
    obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd
    simp only [pure, Except.pure, Front.mem_nubSort, List.mem_append]
    have := List.mem_map_of_mem (f := (·.name)) h0
    tauto
  unfold frontNames
  simp only [Front.mem_nubSort, List.mem_append]
  cases fs <;> tauto

/-- **Each of these lets has a number of its own**: the loader's, or a place in `relD`. -/
theorem front_has {sg : Efc.Sig} {fs : Bool} {f0 : TyFormula} {lf : LFormula TVar} {sf : Load.St} {tnf' : Enf.TNFormula} {pg : EF.Program}
    (h : lformula fs false f0 (sg.usedNames f0) = .ok lf) :
    ∀ c ∈ lf.lets.map (fun d => (d.name, d.args.length)) ++ frontLets false f0 (sg.usedNames f0),
      (sf.numbers.find c.1).isSome ∨ c.1 ∈ StaticCheck.relD sf sg tnf' pg f0 := by
  intro c hc
  have hm : c.1 ∈ (frontNames false f0 (sg.usedNames f0)).2 := by
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact lets_names h d hd
    · exact frontLets_names hc
  cases e : sf.numbers.find c.1 with
  | some k => exact .inl rfl
  | none =>
    refine .inr (List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map.2 ⟨c.1, hm, rfl⟩), by simp [e]⟩)

#print axioms front_has
#print axioms front_one
#print axioms third_one
#print axioms frontLets_sub
#print axioms later_ars
#print axioms dd_ars
end EnfflashVerified.Checks
