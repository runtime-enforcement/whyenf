import Proof.New.Checks.Unrolled
import Proof.New.Checks.Typed

/-! **`unrollLet` succeeds** (`unroll_ok`) on a closed formula with well-formed LETs in which each use of a LET with a constant or a repeated
variable is outside aggregations, and is of a LET without an aggregation or a LET in its body (`NL`). It makes no new variable. -/

namespace EnfflashVerified.Unroll
open Efc Front Alike OwnVars
open Simp (Cl ClF ClL)

section
variable {ν : Type} [VarLike ν]

/-- `isLinear` of `unrollLet`: no constant, no argument twice. -/
def lin (ts : List (Efc.Term ν)) : Bool :=
  !ts.any Term.isConst && (ts.foldl (fun (seen : List (Efc.Term ν)) t => if seen.contains t then seen else seen ++ [t]) []).length == ts.length

mutual
/-- **The uses of LETs with a constant or a repeated variable** are outside aggregations (`a`: inside one), and of LETs whose body is `plain`
    (`K`: the LETs in scope): no aggregation and no LET in it. -/
def NL (K : List (String × Bool)) (a : Bool) : F ν Unit → Prop
  | .mk f _ => NLF K a f
def NLF (K : List (String × Bool)) (a : Bool) : Form ν Unit → Prop
  | .TT | .FF | .eqConst .. | .pred' .. | .flet' .. => True
  | .pred e ts => ∀ p, K.lookup e = some p → lin ts = false → p = true ∧ a = false
  | .flet e _ _ f g => NL K a f ∧ NL ((e, f.plain) :: K) a g
  | .agg _ _ _ _ f | .top _ _ _ _ f => NL K true f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f | .exists _ f | .forall _ f => NL K a f
  | .and _ fs | .or _ fs => NLL K a fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => NL K a f ∧ NL K a g
def NLL (K : List (String × Bool)) (a : Bool) : List (F ν Unit) → Prop
  | [] => True
  | f :: fs => NL K a f ∧ NLL K a fs
end

mutual
/-- `subst` meets no aggregation and no kept LET. -/
def sf : F ν Unit → Bool
  | .mk f _ => sfF f
def sfF : Form ν Unit → Bool
  | .TT | .FF | .eqConst .. | .pred .. => true
  | .agg .. | .top .. | .flet .. => false
  | .flet' _ _ _ _ g => sf g
  | .pred' _ _ f | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f | .exists _ f | .forall _ f => sf f
  | .and _ fs | .or _ fs => sfL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => sf f && sf g
def sfL : List (F ν Unit) → Bool
  | [] => true
  | f :: fs => sf f && sfL fs
end

theorem one_le : ∀ f : G ν, 1 ≤ height f
  | .mk f u => by
    cases f <;> simp only [height, heightF] <;> first | omega | exact one_le _

/-- An atom has no aggregation. -/
theorem atom_sf : ∀ f : G ν, height f ≤ 1 → sf f = true
  | .mk f u, h => by
    cases f with
    | TT | FF | eqConst | pred => simp [sf, sfF]
    | pred' _ _ f | flet' _ _ _ _ f => simp only [height, heightF] at h; rw [sf, sfF]; exact atom_sf f h
    | flet _ _ _ f g | imp _ f g | since _ _ f g | «until» _ _ f g => simp only [height, heightF] at h; have := one_le f; omega
    | agg _ _ _ _ f | top _ _ _ _ f | neg f | «exists» _ f | «forall» _ f | prev _ f | next _ f | once _ f | eventually _ f
    | historically _ f | always _ f | type f _ | label _ f => simp only [height, heightF] at h; have := one_le f; omega
    | and _ fs | or _ fs =>
      simp only [height, heightF] at h
      cases fs with
      | nil => simp [sf, sfF, sfL]
      | cons f fs =>
        exfalso
        have mono : ∀ (fs : List (G ν)) (m : Nat), m ≤ heightL m fs := fun fs => by
          induction fs with
          | nil => intro m; rw [heightL]
          | cons f fs ih => intro m; rw [heightL]; exact (Nat.le_max_left _ _).trans (ih _)
        have h1 := one_le f
        have h2 := mono fs (max 0 (height f))
        rw [heightL] at h; omega

end

section
variable {ν : Type} [VarLike ν] [LawfulBEq ν] [LawVar ν] {S : ν → Prop}

/-- The terms of the map have only variables of `S`. -/
def MV (S : ν → Prop) (m : VMap ν (Efc.Term ν)) : Prop := ∀ p ∈ m, ∀ x ∈ Term.allVars p.2, S x

theorem MV.find {m : VMap ν (Efc.Term ν)} (h : MV S m) {x t} (e : m.find x = some t) : ∀ y ∈ Term.allVars t, S y := by
  unfold VMap.find at e
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 e
  exact h p (List.mem_of_find?_eq_some hp)
theorem MV.filter {m : VMap ν (Efc.Term ν)} (h : MV S m) (q) : MV S (m.filter q) := fun p hp => h p (List.mem_filter.1 hp).1

mutual
theorem sT {m : VMap ν (Efc.Term ν)} (h : MV S m) : ∀ t : Efc.Term ν, (∀ x ∈ Term.allVars t, S x) → ∀ x ∈ Term.allVars (t.subst m), S x
  | .var y, ht => by
    rw [Term.subst]
    cases e : m.find y with
    | none => exact ht
    | some t => exact h.find e
  | .const _, ht => by rw [Term.subst]; exact ht
  | .app f ts, ht => by rw [Term.subst, Term.allVars]; rw [Term.allVars] at ht; exact sTs h ts ht
theorem sTs {m : VMap ν (Efc.Term ν)} (h : MV S m) : ∀ ts : List (Efc.Term ν), (∀ x ∈ Term.allVarsL ts, S x) → ∀ x ∈ Term.allVarsL (ts.map (·.subst m)), S x
  | [], ht => ht
  | t :: ts, ht => by
    simp only [Term.allVarsL, List.mem_append, or_imp, forall_and, List.map_cons] at ht ⊢
    exact ⟨sT h t ht.1, sTs h ts ht.2⟩
end

mutual
theorem fv_mem : ∀ (t : Efc.Term ν) {x : ν}, x ∈ Term.allVars t → x ∈ Term.fvList [t]
  | .var y, x, h => by simpa [Term.fvList, Term.allVars] using h
  | .const _, x, h => by simp [Term.allVars] at h
  | .app f ts, x, h => by
    rw [Term.allVars] at h; simp only [Term.fvList, List.append_nil]; exact fv_mems ts h
theorem fv_mems : ∀ (ts : List (Efc.Term ν)) {x : ν}, x ∈ Term.allVarsL ts → x ∈ Term.fvList ts
  | [], x, h => by simp [Term.allVarsL] at h
  | t :: ts, x, h => by
    rw [Term.allVarsL, List.mem_append] at h
    have a := fun h => fv_mem t (x := x) h
    have b := fun h => fv_mems ts (x := x) h
    cases t <;> simp_all [Term.fvList] <;> tauto
end
theorem fv_iff {ts : List (Efc.Term ν)} {x : ν} : x ∈ Term.fvList ts ↔ x ∈ Term.allVarsL ts := ⟨Uniq.fv_alls ts, fv_mems ts⟩
theorem fv_iff1 {t : Efc.Term ν} {x : ν} : x ∈ Term.fvList [t] ↔ x ∈ Term.allVars t := ⟨Uniq.fv_all t, fv_mem t⟩

/-- What the map gives for `x` has only variables of `B`. -/
def MB (B : ν → Prop) (m : VMap ν (Efc.Term ν)) (x : ν) : Prop := ∀ y ∈ Term.allVars ((m.find x).getD (.var x)), B y

mutual
theorem bT {B : ν → Prop} {m : VMap ν (Efc.Term ν)} : ∀ t : Efc.Term ν, (∀ x ∈ Term.allVars t, MB B m x) → ∀ x ∈ Term.allVars (t.subst m), B x
  | .var y, ht => by rw [Term.subst]; exact ht y (by simp [Term.allVars])
  | .const _, ht => by rw [Term.subst]; simp [Term.allVars]
  | .app f ts, ht => by rw [Term.subst, Term.allVars]; rw [Term.allVars] at ht; exact bTs ts ht
theorem bTs {B : ν → Prop} {m : VMap ν (Efc.Term ν)} : ∀ ts : List (Efc.Term ν), (∀ x ∈ Term.allVarsL ts, MB B m x) → ∀ x ∈ Term.allVarsL (ts.map (·.subst m)), B x
  | [], ht => by simp [Term.allVarsL]
  | t :: ts, ht => by
    simp only [Term.allVarsL, List.mem_append, or_imp, forall_and, List.map_cons] at ht ⊢
    exact ⟨bT t ht.1, bTs ts ht.2⟩
end

/-- The result of `subst` on `f`. -/
def Good (S B : ν → Prop) (r : Except String (G ν)) : Prop := ∃ g, r = .ok g ∧ sf g = true ∧ (∀ x ∈ F.allVars g, S x) ∧ ∀ x ∈ fv g, B x

variable (one : ∀ x y, S x → S y → VarLike.ident x = VarLike.ident y → x = y)
include one

set_option maxHeartbeats 1600000 in
mutual
/-- **`subst` succeeds on a formula without aggregations.** -/
theorem sb : ∀ (f : G ν) {B} {m : VMap ν (Efc.Term ν)}, MV S m → sf f = true → (∀ x ∈ F.allVars f, S x) → (∀ x ∈ fv f, MB B m x) → Good S B (subst m f)
  | .mk f u, B, m, hm, h, hv, hb => by
    rw [sf] at h; rw [F.allVars] at hv; rw [fv] at hb
    cases f with
    | TT | FF => exact ⟨_, by unfold subst; rfl, by simp [sf, sfF], by simpa [F.allVars] using hv, by simp [fv, fvForm]⟩
    | eqConst t c =>
      rw [Form.allVars] at hv; simp only [fvForm, Front.mem_setOfList, fv_iff1] at hb
      exact ⟨_, by unfold subst; rfl, by simp [sf, sfF], by rw [F.allVars, Form.allVars]; exact sT hm t hv, by
        simp only [fv, fvForm, Front.mem_setOfList, fv_iff1]; exact bT t hb⟩
    | pred r ts =>
      rw [Form.allVars] at hv; simp only [fvForm, Front.mem_setOfList, fv_iff] at hb
      exact ⟨_, by unfold subst; rfl, by simp [sf, sfF], by rw [F.allVars, Form.allVars]; exact sTs hm ts hv, by
        simp only [fv, fvForm, Front.mem_setOfList, fv_iff]; exact bTs ts hb⟩
    | agg | top | flet => simp [sfF] at h
    | pred' r ts f =>
      simp only [Form.allVars, List.mem_append, or_imp, forall_and] at hv; rw [sfF] at h
      simp only [fvForm, Front.mem_setUnion, Front.mem_setOfList, fv_iff, or_imp, forall_and] at hb
      obtain ⟨g, e, a, b, c⟩ := sb f hm h hv.2 hb.2
      exact ⟨_, by unfold subst; dsimp only; rw [e]; rfl, by rw [sf, sfF]; exact a, by
        simp only [F.allVars, Form.allVars, List.mem_append, or_imp, forall_and]; exact ⟨sTs hm ts hv.1, b⟩, by
        simp only [fv, fvForm, Front.mem_setUnion, Front.mem_setOfList, fv_iff, or_imp, forall_and]; exact ⟨bTs ts hb.1, c⟩⟩
    | flet' r en ps f k =>
      simp only [Form.allVars, List.mem_append, or_imp, forall_and] at hv; rw [sfF] at h; simp only [fvForm] at hb
      obtain ⟨g, e, a, b, c⟩ := sb k hm h hv.2 hb
      exact ⟨_, by unfold subst; dsimp only; rw [e]; rfl, by rw [sf, sfF]; exact a, by
        simp only [F.allVars, Form.allVars, List.mem_append, or_imp, forall_and]; exact ⟨hv.1, b⟩, by simp only [fv, fvForm]; exact c⟩
    | «exists» y f | «forall» y f =>
      simp only [Form.allVars, List.mem_cons, or_imp, forall_and, forall_eq] at hv; rw [sfF] at h
      simp only [fvForm, List.mem_filter, bne_iff_ne, ne_eq] at hb
      obtain ⟨g, e, a, b, c⟩ := sb f (m := m.remove y) (B := fun z => z = y ∨ B z) (hm.filter _) h hv.2 (fun x hx => by
        unfold MB; rw [Front.find_remove]
        by_cases hxy : x = y
        · rw [if_pos (by simp [hxy])]; simp [Term.allVars, hxy]
        · rw [if_neg (by simpa using fun e => hxy e.symm)]
          exact fun z hz => .inr (hb x ⟨hx, fun e => hxy (one x y (hv.2 x (fv_allVars f x hx)) hv.1 e)⟩ z hz))
      exact ⟨_, by unfold subst; dsimp only; rw [e]; rfl, by rw [sf, sfF]; exact a, by
        simp only [F.allVars, Form.allVars, List.mem_cons, or_imp, forall_and, forall_eq]; exact ⟨hv.1, b⟩, by
        simp only [fv, fvForm, List.mem_filter, bne_iff_ne, ne_eq]
        exact fun x hx => (c x hx.1).resolve_left fun e => hx.2 (e ▸ rfl)⟩
    | neg f | prev _ f | next _ f | once _ f | eventually _ f | historically _ f | always _ f | type f _ | label _ f =>
      rw [Form.allVars] at hv; rw [sfF] at h; simp only [fvForm] at hb
      obtain ⟨g, e, a, b, c⟩ := sb f hm h hv hb
      exact ⟨_, by unfold subst; dsimp only; rw [e]; rfl, by rw [sf, sfF]; exact a, by rw [F.allVars, Form.allVars]; exact b, by simp only [fv, fvForm]; exact c⟩
    | and _ fs | or _ fs =>
      rw [Form.allVars] at hv; rw [sfF] at h; simp only [fvForm, Front.mem_setOfList] at hb
      obtain ⟨g, e, a, b, c⟩ := sbL fs hm h hv hb
      exact ⟨_, by unfold subst; dsimp only; rw [e]; rfl, by rw [sf, sfF]; exact a, by rw [F.allVars, Form.allVars]; exact b, by
        simp only [fv, fvForm, Front.mem_setOfList]; exact c⟩
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      simp only [Form.allVars, List.mem_append, or_imp, forall_and] at hv; simp only [sfF, Bool.and_eq_true] at h
      simp only [fvForm, Front.mem_setUnion, or_imp, forall_and] at hb
      obtain ⟨g, e, a, b, c⟩ := sb f hm h.1 hv.1 hb.1
      obtain ⟨g', e', a', b', c'⟩ := sb k hm h.2 hv.2 hb.2
      exact ⟨_, by unfold subst; dsimp only; rw [e, e']; rfl, by rw [sf, sfF, a, a']; rfl, by
        simp only [F.allVars, Form.allVars, List.mem_append, or_imp, forall_and]; exact ⟨b, b'⟩, by
        simp only [fv, fvForm, Front.mem_setUnion, or_imp, forall_and]; exact ⟨c, c'⟩⟩
theorem sbL : ∀ (fs : List (G ν)) {B} {m : VMap ν (Efc.Term ν)}, MV S m → sfL fs = true → (∀ x ∈ F.allVarsL fs, S x) → (∀ x ∈ fvs fs, MB B m x) →
    ∃ gs, substList m fs = .ok gs ∧ sfL gs = true ∧ (∀ x ∈ F.allVarsL gs, S x) ∧ ∀ x ∈ fvs gs, B x
  | [], B, m, hm, h, hv, hb => ⟨[], by unfold substList; rfl, by rw [sfL], hv, by simp [fvs]⟩
  | f :: fs, B, m, hm, h, hv, hb => by
    simp only [F.allVarsL, List.mem_append, or_imp, forall_and] at hv; simp only [sfL, Bool.and_eq_true] at h
    simp only [fvs, List.mem_append, or_imp, forall_and] at hb
    obtain ⟨g, e, a, b, c⟩ := sb f hm h.1 hv.1 hb.1
    obtain ⟨g', e', a', b', c'⟩ := sbL fs hm h.2 hv.2 hb.2
    exact ⟨g :: g', by unfold substList; rw [e, e']; rfl, by rw [sfL, a, a']; rfl, by
      simp only [F.allVarsL, List.mem_append, or_imp, forall_and]; exact ⟨b, b'⟩, by
      simp only [fvs, List.mem_append, or_imp, forall_and]; exact ⟨c, c'⟩⟩
end
omit one

/-- `substOf` succeeds. -/
theorem of_ok : ∀ (xs : List ν) (ts : List (Efc.Term ν)) (m : VMap ν (Efc.Term ν)), xs.Nodup → (∀ x ∈ xs, m.find x = none) → MV S m →
    (∀ x ∈ Term.allVarsL ts, S x) → ts.length = xs.length →
    ∃ m', (xs.zip ts).foldlM (fun (m : VMap ν (Efc.Term ν)) (p : ν × Efc.Term ν) =>
      if (m.find p.1).isSome then (.error "Map.of_alist_exn: duplicate key" : Except String _) else .ok (m.set p.1 p.2)) m = .ok m' ∧ MV S m' ∧
      (∀ x t, m.find x = some t → m'.find x = some t) ∧ ∀ x ∈ xs, ∃ t, m'.find x = some t ∧ ∀ y ∈ Term.allVars t, y ∈ Term.allVarsL ts
  | [], ts, m, _, _, hm, _, _ => ⟨m, by simp; rfl, hm, fun _ _ h => h, fun _ h => by cases h⟩
  | x :: xs, [], m, _, _, hm, _, hl => by simp at hl
  | x :: xs, t :: ts, m, hn, hf, hm, ht, hl => by
    rw [List.nodup_cons] at hn
    simp only [Term.allVarsL, List.mem_append, or_imp, forall_and] at ht
    obtain ⟨m', e, h, k1, k2⟩ := of_ok xs ts (m.set x t) hn.2 (fun y hy => by
      rw [Front.find_set', if_neg]; exact hf y (List.mem_cons_of_mem _ hy)
      intro e; exact hn.1 (eq_of_beq e ▸ hy)) (fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ht.1
        · exact hm p (List.mem_filter.1 hp).1) ht.2 (by simpa using hl)
    refine ⟨m', ?_, h, fun y s hy => k1 y s ?_, fun y hy => ?_⟩
    rotate_left 1
    · rw [Front.find_set', if_neg]; exact hy
      intro e; rw [← eq_of_beq e, hf x List.mem_cons_self] at hy; cases hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨t, k1 _ _ (by rw [Front.find_set']; simp), fun z hz => List.mem_append_left _ hz⟩
      · obtain ⟨s, h1, h2⟩ := k2 y hy; exact ⟨s, h1, fun z hz => List.mem_append_right _ (h2 z hz)⟩
    rw [List.zip_cons_cons, List.foldlM_cons]
    simp only [hf x List.mem_cons_self, Option.isSome_none, Bool.false_eq_true, if_false]
    exact e

theorem substOf_ok {xs : List ν} {ts : List (Efc.Term ν)} (hl : ts.length = xs.length) (hn : xs.Nodup) (ht : ∀ x ∈ Term.allVarsL ts, S x) :
    ∃ m, substOf xs ts = .ok m ∧ MV S m ∧ ∀ x ∈ xs, ∃ t, m.find x = some t ∧ ∀ y ∈ Term.allVars t, y ∈ Term.allVarsL ts := by
  obtain ⟨m, e, h, -, k⟩ := of_ok xs ts [] hn (fun _ _ => rfl) (fun _ h => by cases h) ht hl
  refine ⟨m, ?_, h, k⟩
  unfold substOf zipExn VMap.ofListExn
  rw [if_pos (by simpa using hl.symm)]
  exact e
end

/-! ### `unrollLet` -/

variable {S : TVar → Prop}

/-- The LETs in scope: their numbers of parameters (`KC`), whether their bodies are plain (`KN`), and what `unrollLet` has for them. -/
def Env (S : TVar → Prop) (KC : List (String × Nat)) (KN : List (String × Bool)) (v : AMap (Bool × List TVar × TyFormula)) : Prop :=
  ∀ r, (KN.lookup r = none ∧ v.find r = none) ∨ ∃ n p b xs e, KC.lookup r = some n ∧ KN.lookup r = some p ∧ v.find r = some (b, xs, e) ∧
    xs.length = n ∧ xs.Nodup ∧ (∀ x ∈ F.allVars e, S x) ∧ (∀ x ∈ fv e, x ∈ xs) ∧ ((b = false ∨ p = true) → sf e = true)

/-- What `unrollLet` gives for `f`; `p`: `f` is plain. -/
def Out (S B : TVar → Prop) (p : Bool) (r : Except String TyFormula) : Prop := ∃ g, r = .ok g ∧ (p = true → sf g = true) ∧ (∀ x ∈ F.allVars g, S x) ∧ ∀ x ∈ fv g, B x

variable (one : ∀ x y : TVar, S x → S y → x.1 = y.1 → x = y)
include one

set_option maxHeartbeats 3200000 in
mutual
theorem un : ∀ (f : TyFormula) {KC KN a B v}, Env S KC KN v → Cl S KC B f → NL KN a f → Out S B f.plain (unrollLet true v f false)
  | .mk f u, KC, KN, a, B, v, hE, c, h => by
    rw [Cl] at c; rw [NL] at h
    cases f with
    | TT | FF => exact ⟨_, by unfold unrollLet; rfl, by simp [sf, sfF], by simp [F.allVars, Form.allVars], by simp [fv, fvForm]⟩
    | eqConst t d =>
      rw [ClF] at c
      exact ⟨_, by unfold unrollLet; rfl, by simp [sf, sfF], by rw [F.allVars, Form.allVars]; exact fun x hx => (c x hx).1, by
        simp only [fv, fvForm, Front.mem_setOfList, fv_iff1]; exact fun x hx => (c x hx).2⟩
    | pred r ts =>
      rw [ClF] at c; rw [NLF] at h
      have hts : ∀ x ∈ Term.allVarsL ts, S x := fun x hx => (c.1 x hx).1
      have keep : (∀ x ∈ F.allVars (F.mk (Form.pred r ts) u), S x) ∧ ∀ x ∈ fv (F.mk (Form.pred r ts) u), B x := by
        simp only [F.allVars, Form.allVars, fv, fvForm, Front.mem_setOfList, fv_iff]; exact ⟨hts, fun x hx => (c.1 x hx).2⟩
      rcases hE r with ⟨-, e⟩ | ⟨n, p, b, xs, d, e1, e2, e3, e4, e5, e6, e8, e7⟩
      · exact ⟨_, by unfold unrollLet; simp only [e]; rfl, by simp [sf, sfF], keep⟩
      · obtain ⟨m, em, hm, hx⟩ := substOf_ok (S := S) ((c.2 n e1).trans e4.symm) e5 hts
        have sub : sf d = true → ∃ g, subst m d = .ok g ∧ sf (F.mk (Form.pred' r ts g) u) = true ∧
            (∀ x ∈ F.allVars (F.mk (Form.pred' r ts g) u), S x) ∧ ∀ x ∈ fv (F.mk (Form.pred' r ts g) u), B x := fun hs => by
          obtain ⟨g, eg, sg, vg, bg⟩ := sb one d (B := B) hm hs e6 fun x hd => by
            obtain ⟨t, h1, h2⟩ := hx x (e8 x hd)
            unfold MB; rw [h1]; exact fun y hy => (c.1 y (h2 y hy)).2
          exact ⟨g, eg, by rw [sf, sfF]; exact sg, by
            simp only [F.allVars, Form.allVars, List.mem_append, or_imp, forall_and]; exact ⟨hts, vg⟩, by
            simp only [fv, fvForm, Front.mem_setUnion, Front.mem_setOfList, fv_iff, or_imp, forall_and]; exact ⟨fun x hx => (c.1 x hx).2, bg⟩⟩
        cases b with
        | false =>
          obtain ⟨g, eg, o1, o2⟩ := sub (e7 (.inl rfl))
          refine ⟨_, ?_, fun _ => o1, o2⟩
          unfold unrollLet; simp only [e3, em, bind, Except.bind, eg, pure, Except.pure]
        | true =>
          cases hl : lin ts with
          | true =>
            refine ⟨_, ?_, fun _ => ?_, keep⟩
            · unfold unrollLet; simp only [e3]; rw [lin] at hl; simp only [hl, if_true]; rfl
            · simp [sf, sfF]
          | false =>
            obtain ⟨g, eg, o1, o2⟩ := sub (e7 (.inr (h p e2 hl).1))
            refine ⟨_, ?_, fun _ => o1, o2⟩
            unfold unrollLet; simp only [e3]; rw [lin] at hl; simp only [hl, Bool.false_eq_true, if_false, em, bind, Except.bind, eg, pure, Except.pure]
    | pred' | flet' => simp [ClF] at c
    | flet r en ps f k =>
      rw [ClF] at c; rw [NLF] at h
      obtain ⟨g, e, s1, v1, b1⟩ := un f hE c.2.1 h.1
      have hfv : isSub (fv g) (ps.map (·.1)) = true := Simp.sub_ok b1
      have hE' : ∀ b, (b = false → sf g = true) → Env S ((r, ps.length) :: KC) ((r, f.plain) :: KN) (v.set r (b, ps.map (·.1), g)) := by
        intro b hb q
        rw [find_set]
        by_cases hq : q = r
        · subst hq
          exact .inr ⟨ps.length, f.plain, b, _, g, by simp [List.lookup], by simp [List.lookup], by rw [if_pos rfl], by simp,
            List.Nodup.of_map _ c.1.2, v1, b1, fun h => h.elim hb s1⟩
        · have hb : (q == r) = false := by simpa using hq
          simp only [List.lookup, hb, if_neg hq]; exact hE q
      by_cases hh : height g > 1
      · obtain ⟨g', e', s2, v2, b2⟩ := un k (hE' true (by simp)) c.2.2 h.2
        refine ⟨F.mk (.flet r en ps g g') u, ?_, fun h => by simp [F.plain, Form.plain] at h, ?_, by simp only [fv, fvForm]; exact b2⟩
        · unfold unrollLet; dsimp only; rw [e]
          simp only [bind, Except.bind, Bool.false_eq_true, if_false, hh, hfv, decide_true, Bool.and_self, if_true, e', pure, Except.pure]
        · simp only [F.allVars, Form.allVars, List.mem_append, or_imp, forall_and]; exact ⟨⟨c.1.1, v1⟩, v2⟩
      · obtain ⟨g', e', s2, v2, b2⟩ := un k (hE' false fun _ => atom_sf g (by omega)) c.2.2 h.2
        refine ⟨F.mk (.flet' r en ps g g') u, ?_, fun h => by simp [F.plain, Form.plain] at h, ?_, by simp only [fv, fvForm]; exact b2⟩
        · unfold unrollLet; dsimp only; rw [e]
          simp only [bind, Except.bind, Bool.false_eq_true, if_false, hh, hfv, decide_false, Bool.and_false, Bool.false_and, e', pure, Except.pure]
        · simp only [F.allVars, Form.allVars, List.mem_append, or_imp, forall_and]; exact ⟨⟨c.1.1, v1⟩, v2⟩
    | agg s op t ys f =>
      rw [ClF] at c; rw [NLF] at h
      obtain ⟨g, e, s1, v1, b1⟩ := un f hE c.2 h
      refine ⟨_, by unfold unrollLet; dsimp only; rw [e]; rfl, fun h => by simp [F.plain, Form.plain] at h, ?_, ?_⟩
      · simp only [F.allVars, Form.allVars, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq]
        exact ⟨⟨⟨c.1.1.1.1, c.1.2⟩, fun x hx => (c.1.1.2 x hx).1⟩, v1⟩
      · simp only [fv, fvForm, Front.mem_setOfList, List.mem_cons, or_imp, forall_and, forall_eq]
        exact ⟨c.1.1.1.2, fun x hx => (c.1.1.2 x hx).2⟩
    | top ss op ts ys f =>
      rw [ClF] at c; rw [NLF] at h
      obtain ⟨g, e, s1, v1, b1⟩ := un f hE c.2 h
      refine ⟨_, by unfold unrollLet; dsimp only; rw [e]; rfl, fun h => by simp [F.plain, Form.plain] at h, ?_, ?_⟩
      · simp only [F.allVars, Form.allVars, List.mem_append, or_imp, forall_and]
        exact ⟨⟨⟨fun x hx => (c.1.1.1 x hx).1, c.1.2⟩, fun x hx => (c.1.1.2 x hx).1⟩, v1⟩
      · simp only [fv, fvForm, Front.mem_setOfList, List.mem_append, or_imp, forall_and]
        exact ⟨fun x hx => (c.1.1.1 x hx).2, fun x hx => (c.1.1.2 x hx).2⟩
    | «exists» y f | «forall» y f =>
      rw [ClF] at c; rw [NLF] at h
      obtain ⟨g, e, s1, v1, b1⟩ := un f hE c.2 h
      refine ⟨_, by unfold unrollLet; dsimp only; rw [e]; rfl, fun h => by rw [sf, sfF]; exact s1 (by simpa [F.plain, Form.plain] using h), ?_, ?_⟩
      · simp only [F.allVars, Form.allVars, List.mem_cons, or_imp, forall_and, forall_eq]; exact ⟨c.1, v1⟩
      · simp only [fv, fvForm, List.mem_filter, bne_iff_ne, ne_eq]
        exact fun x hx => (b1 x hx.1).resolve_left fun e => hx.2 (e ▸ rfl)
    | neg f | prev _ f | next _ f | once _ f | eventually _ f | historically _ f | always _ f | type f _ | label _ f =>
      rw [ClF] at c; rw [NLF] at h
      obtain ⟨g, e, s1, v1, b1⟩ := un f hE c h
      exact ⟨_, by unfold unrollLet; dsimp only; rw [e]; rfl, fun h => by rw [sf, sfF]; exact s1 (by simpa [F.plain, Form.plain] using h), by
        rw [F.allVars, Form.allVars]; exact v1, by simp only [fv, fvForm]; exact b1⟩
    | and _ fs | or _ fs =>
      rw [ClF] at c; rw [NLF] at h
      obtain ⟨g, e, s1, v1, b1⟩ := unL fs hE c h
      exact ⟨_, by unfold unrollLet; dsimp only; rw [e]; rfl, fun h => by rw [sf, sfF]; exact s1 (by simpa [F.plain, Form.plain] using h), by
        rw [F.allVars, Form.allVars]; exact v1, by simp only [fv, fvForm, Front.mem_setOfList]; exact b1⟩
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      rw [ClF] at c; rw [NLF] at h
      obtain ⟨g, e, s1, v1, b1⟩ := un f hE c.1 h.1
      obtain ⟨g', e', s2, v2, b2⟩ := un k hE c.2 h.2
      refine ⟨_, by unfold unrollLet; dsimp only; rw [e, e']; rfl, fun h => ?_, ?_, ?_⟩
      · simp only [F.plain, Form.plain, Bool.and_eq_true] at h
        rw [sf, sfF, s1 h.1, s2 h.2]; rfl
      · simp only [F.allVars, Form.allVars, List.mem_append, or_imp, forall_and]; exact ⟨v1, v2⟩
      · simp only [fv, fvForm, Front.mem_setUnion, or_imp, forall_and]; exact ⟨b1, b2⟩
theorem unL : ∀ (fs : List TyFormula) {KC KN a B v}, Env S KC KN v → ClL S KC B fs → NLL KN a fs →
    ∃ gs, unrollLetL true v fs false = .ok gs ∧ (F.plainList fs = true → sfL gs = true) ∧ (∀ x ∈ F.allVarsL gs, S x) ∧ ∀ x ∈ fvs gs, B x
  | [], KC, KN, a, B, v, hE, c, h => ⟨[], by unfold unrollLetL; rfl, fun _ => by rw [sfL], by simp [F.allVarsL], by simp [fvs]⟩
  | f :: fs, KC, KN, a, B, v, hE, c, h => by
    rw [ClL] at c; rw [NLL] at h
    obtain ⟨g, e, s1, v1, b1⟩ := un f hE c.1 h.1
    obtain ⟨g', e', s2, v2, b2⟩ := unL fs hE c.2 h.2
    refine ⟨g :: g', by unfold unrollLetL; rw [e, e']; rfl, fun h => ?_, ?_, ?_⟩
    · simp only [F.plainList, Bool.and_eq_true] at h
      rw [sfL, s1 h.1, s2 h.2]; rfl
    · simp only [F.allVarsL, List.mem_append, or_imp, forall_and]; exact ⟨v1, v2⟩
    · simp only [fvs, List.mem_append, or_imp, forall_and]; exact ⟨b1, b2⟩
end
omit one

/-- **`unrollLet` succeeds**, passes its check, and its result has one type for each name of a variable. `g`: the formula before `vsimp`. -/
theorem unroll_ok {f g : TyFormula} (one : OneType.One g) (c : Cl (· ∈ F.allVars g) [] (fun _ => False) f) (h : NL [] false f) :
    ∃ f5, unrollLet true [] f false = .ok f5 ∧ passOk f f5 = true ∧ oneTypeEach f5 = true ∧ (∀ x ∈ F.allVars f5, x ∈ F.allVars g) ∧ fv f5 = [] := by
  obtain ⟨f5, e, -, v, b⟩ := un (S := (· ∈ F.allVars g)) (fun x y hx hy e => one x hx y hy e) f (KC := []) (KN := []) (v := []) (fun r => .inl ⟨rfl, rfl⟩) c h
  exact ⟨f5, e, Simp.unroll_pass c e, OneType.one_iff.2 fun x hx y hy e => one x (v x hx) y (v y hy) e, v, List.eq_nil_iff_forall_not_mem.2 b⟩

#print axioms unroll_ok
end EnfflashVerified.Unroll
