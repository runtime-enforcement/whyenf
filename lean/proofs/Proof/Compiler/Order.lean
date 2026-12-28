/-
  C1, the order of columns: the arguments of an aggregation are written in the order of its
  columns and kept in the order of its groups and results (`Load.ordered`). The order is a
  permutation (the loader checks it), so a list of terms evaluates in either order to the same
  values, permuted (`mapM_ordFn`).
-/
import Proof.Compiler.LoadSem

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} [Vals V]

variable {α β : Type}

theorem mapM_some_of {f : α → Option β} : ∀ {l : List α} {l' : List β},
    List.Forall₂ (fun a b => f a = some b) l l' → l.mapM f = some l'
  | [], [], _ => rfl
  | a :: l, b :: l', .cons h hs => by simp [List.mapM_cons, h, mapM_some_of hs]

theorem mapM_none {f : α → Option β} : ∀ {l : List α}, l.mapM f = none → ∃ a ∈ l, f a = none
  | [], h => by simp at h
  | a :: l, h => by
    cases ha : f a with
    | none => exact ⟨a, .head _, ha⟩
    | some b =>
      cases hl : l.mapM f with
      | none => obtain ⟨c, hc, h'⟩ := mapM_none hl; exact ⟨c, .tail _ hc, h'⟩
      | some l' => simp [List.mapM_cons, ha, hl] at h

theorem mapM_none_of {f : α → Option β} : ∀ {l : List α} {a : α}, a ∈ l → f a = none → l.mapM f = none
  | b :: l, a, hm, ha => by
    rcases List.mem_cons.1 hm with rfl | hm
    · simp [List.mapM_cons, ha]
    · cases hb : f b <;> simp [List.mapM_cons, hb, mapM_none_of hm ha]

/-- A valid order of columns: a permutation of the positions. -/
def ValidOrd (order : List Nat) (n : Nat) : Prop := order.length = n ∧ ∀ j < n, j ∈ order

theorem ValidOrd.nodup {order : List Nat} {n : Nat} (h : ValidOrd order n) : order.Nodup := by
  have hsub : (List.range n).Subperm order :=
    (List.nodup_range).subperm fun j hj => h.2 j (List.mem_range.1 hj)
  have hp := hsub.perm_of_length_le (by rw [h.1, List.length_range])
  exact hp.nodup_iff.1 List.nodup_range

theorem ValidOrd.idx_lt {order : List Nat} {n : Nat} (h : ValidOrd order n) {j : Nat} (hj : j < n) :
    order.idxOf j < n := by
  rw [← h.1]; exact List.idxOf_lt_length_of_mem (h.2 j hj)

theorem ValidOrd.mem_lt {order : List Nat} {n : Nat} (h : ValidOrd order n) {j : Nat} (hj : j ∈ order) :
    j < n := by
  have hsub : (List.range n).Subperm order :=
    (List.nodup_range).subperm fun j hj => h.2 j (List.mem_range.1 hj)
  have hp := hsub.perm_of_length_le (by rw [h.1, List.length_range])
  exact List.mem_range.1 (hp.mem_iff.2 hj)

/-- Each position is the image of the column that holds it. -/
theorem ValidOrd.idx_get {order : List Nat} {n : Nat} (h : ValidOrd order n) {k : Nat}
    (hk : k < order.length) : order.idxOf (order[k]) = k :=
  List.Nodup.idxOf_getElem h.nodup k hk

theorem ordFn_length [Inhabited α] {order : List Nat} {l : List α} :
    (ordFn (some order) l).length = l.length := by simp [ordFn]

theorem ordFn_map [Inhabited α] [Inhabited β] {order : List Nat} {l : List α} (f : α → β)
    (h : ValidOrd order l.length) : ordFn (some order) (l.map f) = (ordFn (some order) l).map f := by
  simp only [ordFn, List.length_map, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hi := h.idx_lt (List.mem_range.1 hj)
  simp only [Function.comp, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hi), Option.map_some,
    Option.getD_some]

/-- **Evaluation in the order of the columns.** -/
theorem mapM_ordFn [Inhabited α] [Inhabited β] {f : α → Option β} {order : List Nat} {l : List α}
    (h : ValidOrd order l.length) :
    (ordFn (some order) l).mapM f = (l.mapM f).map (ordFn (some order)) := by
  cases hm : l.mapM f with
  | some ds =>
    have hF := mapM_some hm
    have hlen := hF.length_eq
    simp only [Option.map_some]
    apply mapM_some_of
    simp only [ordFn, ← hlen]
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have hj : j < l.length := by simpa using h1
    have hi := h.idx_lt hj
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [← hlen]; exact hi)]
    simp only [Option.getD_some]
    exact List.forall₂_iff_get.1 hF |>.2 _ hi (by rw [← hlen]; exact hi)
  | none =>
    simp only [Option.map_none]
    obtain ⟨a, ha, hfa⟩ := mapM_none hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    apply mapM_none_of _ hfa
    have hok : k < order.length := by rw [h.1]; exact hk
    have hj : order[k] < l.length := h.mem_lt (List.getElem_mem hok)
    simp only [ordFn, List.mem_map, List.mem_range]
    refine ⟨order[k], hj, ?_⟩
    rw [ValidOrd.idx_get h hok, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

theorem forall2_ordFn [Inhabited α] [Inhabited β] {R : α → β → Prop} {order : List Nat} {l : List α}
    {l' : List β} (h : List.Forall₂ R l l') (hv : ValidOrd order l.length) :
    List.Forall₂ R (ordFn (some order) l) (ordFn (some order) l') := by
  have hlen := h.length_eq
  simp only [ordFn, ← hlen]
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun j h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  have hj : j < l.length := by simpa using h1
  have hi := hv.idx_lt hj
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [← hlen]; exact hi)]
  exact List.forall₂_iff_get.1 h |>.2 _ hi (by rw [← hlen]; exact hi)

variable {S : EnfflashCore.Sem V}

/-- Only to state `ordFn` on values: a valid order never takes the default. -/
instance : Inhabited V := ⟨Vals.of (.bool false)⟩
instance : Inhabited (Draft.Term S.voc.toNames) := ⟨.const (default : V)⟩

/-- The structure `σC` is `σP` with the arguments of each relation in the order of its
    columns `ord` (where that order is valid), and the same comparisons. -/
structure Reord (M : EFNames V) (ord : AMap (List Nat)) (σP σC : Draft.Str S.voc) : Prop where
  ev : ∀ i n (ds : List V), (∀ o, ord.find n = some o → ValidOrd o ds.length) →
    ((M.rel n, ds) ∈ σP.D i ↔ (M.rel n, ordFn (ord.find n) ds) ∈ σC.D i)
  cmp : ∀ i op (ds : List V), (M.cmp op, ds) ∈ σP.D i ↔ (M.cmp op, ds) ∈ σC.D i

theorem teTs_eq_map (M : EFNames V) : ∀ ts : List EF.TE, teTs (S := S) M ts = ts.map (teT M)
  | [] => rfl
  | t :: ts => by simp [teTs, teTs_eq_map M ts]

variable {M : EFNames V} {sf : Load.St}

/-- **A filter means the same in program order on `σP` and in column order on `σC`.** -/
theorem feF_feC {σP σC : Draft.Str S.voc} {ord : AMap (List Nat)} (hR : Reord M ord σP σC)
    (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) :
    ∀ (e : EF.FE) {cf : Core.Filter}, FilterIs sf ord e cf →
      ((feF M e).sat σP v i ↔ (feC (S := S) M ord e).sat σC v i)
  | .bool b, cf, h => by cases b <;> rfl
  | .lookup n args, cf, h => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨_, out, ho, _⟩ := h
    simp only [feF, feC, Draft.Formula.sat]
    cases hn : ord.find n with
    | none =>
      have := hR.ev i n ((teTs (S := S) M args).map (Term.eval S.voc v)) (fun o h => by rw [hn] at h; cases h)
      simpa only [hn, ordFn] using this
    | some order =>
      simp only [OrdList, hn] at ho
      have hv : ValidOrd order args.length := ⟨ho.1, ho.2.1⟩
      have hv' : ValidOrd order ((teTs (S := S) M args).map (Term.eval S.voc v)).length := by
        rw [teTs_eq_map]; simpa using hv
      have := hR.ev i n ((teTs (S := S) M args).map (Term.eval S.voc v)) (fun o ho' => by
        rw [hn] at ho'; cases ho'; exact hv')
      rw [hn] at this
      rw [this, teTs_eq_map, teTs_eq_map, List.map_map, ordFn_map _ hv]
      simp only [ordFn_map _ hv, List.map_map]
  | .cmp l op r, cf, h => by
    simp only [feF, feC, Draft.Formula.sat]
    exact hR.cmp i op _
  | .and a b, cf, h => by
    cases cf <;> first | exact h.elim | skip
    simp only [feF, feC, Draft.Formula.sat, feF_feC hR v i a h.1, feF_feC hR v i b h.2]
  | .or a b, cf, h => by
    cases cf <;> first | exact h.elim | skip
    simp only [feF, feC, UFormula.or, Draft.Formula.sat, feF_feC hR v i a h.1, feF_feC hR v i b h.2]
  | .not a, cf, h => by
    cases cf <;> first | exact h.elim | skip
    simp only [feF, feC, Draft.Formula.sat, feF_feC hR v i a h]

theorem conjIs_atoms {ord : AMap (List Nat)} : ∀ {lo hi : Nat} {g : List EF.GP} {cas : List Core.Atom},
    ConjIs sf ord lo hi g cas → ∀ p ∈ g, ∃ lo' hi' ca, AtomIs sf ord lo' hi' p ca
  | _, _, [], [], _, p, hp => by cases hp
  | lo, hi, q :: g, a :: cas, ⟨mid, _, _, ha, hc⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨mid, hi, a, ha⟩
    · exact conjIs_atoms hc p hp
  | _, _, [], _ :: _, h, _, _ | _, _, _ :: _, [], h, _, _ => h.elim

/-- **A pattern in program order on `σP` holds in column order on `σC`.** -/
theorem gp_reord {σP σC : Draft.Str S.voc} {ord : AMap (List Nat)} (hR : Reord M ord σP σC)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} {lo hi : Nat} {p : EF.GP} {ca : Core.Atom} (ha : AtomIs sf ord lo hi p ca)
    (hp : GPHolds M σP v i p) : GPHoldsC (M := M) ord σC v i p := by
  cases p <;> cases ca <;> simp only [AtomIs] at ha
  · rename_i ep q cargs
    obtain ⟨_, out, ho, _⟩ := ha
    obtain ⟨⟨e, ds⟩, hev, he, hm⟩ := hp
    simp only at he hm; subst he
    have hlen := hm.length_eq
    cases hn : ord.find ep.name with
    | none =>
      have := (hR.ev i ep.name ds (fun o h => by rw [hn] at h; cases h)).1 hev
      rw [hn] at this
      exact ⟨_, this, rfl, by rw [hn]; exact hm⟩
    | some order =>
      simp only [OrdList, hn] at ho
      have hv : ValidOrd order ep.args.length := ⟨ho.1, ho.2.1⟩
      have := (hR.ev i ep.name ds (fun o h => by
        rw [hn] at h; cases h; rw [← hlen]; exact hv)).1 hev
      rw [hn] at this
      exact ⟨_, this, rfl, by rw [hn]; exact forall2_ordFn hm hv⟩
  · exact hp

/-- **An `.ef` clause in program order on `σP` holds in column order on `σC`** (for what the
    loader gives of it, `clause_is`). -/
theorem eholds_reord {σP σC : Draft.Str S.voc} {ord : AMap (List Nat)} (hR : Reord M ord σP σC)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} {c' : EF.EClause} {cc : Core.Clause}
    (hg : ConjsIs sf ord (c'.patterns.filter (!·.isEmpty)) cc.guards)
    (hf : FilterIs sf ord c'.filter cc.filter) (hs : EHolds M σP v i c') :
    EHoldsC (M := M) ord σC v i c' := by
  obtain ⟨hgs, hfs⟩ := hs
  refine ⟨?_, (feF_feC hR v i c'.filter hf).1 hfs⟩
  rcases hgs with hnil | ⟨g, hgm, hgh⟩
  · exact .inl hnil
  · right
    refine ⟨g, hgm, fun p hp => ?_⟩
    have hg' : g ∈ c'.patterns.filter (!·.isEmpty) := by
      refine List.mem_filter.2 ⟨hgm, ?_⟩
      cases g; cases hp; rfl
    obtain ⟨cas, _, lo, hi, hci, _⟩ := conjsIs_mem hg g hg'
    obtain ⟨lo', hi', ca, ha⟩ := conjIs_atoms hci p hp
    exact gp_reord hR ha (hgh p hp)

end EnfflashVerified
