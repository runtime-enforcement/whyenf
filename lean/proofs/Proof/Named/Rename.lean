/-
  **Formulas by names and by numbers hold alike**: `RF Q` relates a formula over the named
  vocabulary (`Gen.voc`, `Spec/Tool.lean`) with one over the numbers of a semantics `S`; related formulas
  hold alike on structures with the same events up to the numbering `Q` (`rf_sat`).
-/
import Spec.Alg
import Spec.Final

namespace EnfflashVerified.Gen
open Named Paper Aeneas Aeneas.Std EnfflashCore
open Classical

variable {V : Type} [Vals V]

variable {M : Meaning V} {E : Finset (String × ℕ)} {S : Sem V}

/-- A structure of the named vocabulary has the event `n(args)` at `i`. -/
def HasA (T : Str (voc M E).toSignature) (i : ℕ) (n : String) (args : List V) : Prop :=
  ∃ ev ∈ T.D i, ev.e.1.1 = n ∧ ev.args = args

def HasB (T : Str S.voc.toSignature) (i : ℕ) (p : U32) (args : List V) : Prop :=
  ∃ ev ∈ T.D i, ev.e = p ∧ ev.args = args

/-- The rows `L` (undefined ones being `none`) have the result `y` by `ω`. -/
def AggVal (Voc : Vocabulary) (ω : Voc.Ω) (L : Multiset (Option (List Voc.𝔻))) (y : Option (List Voc.𝔻)) : Prop :=
  ∃ X : Multiset (Fin (Voc.ι' ω).1 → Voc.𝔻), X.map some = L.map (fun r => r.bind (toVec _)) ∧
    ∃ w, y.bind (toVec _) = some w ∧ w ∈ Voc.ωhat ω X

/-- The variables `X` and the events `K`, numbered apart by `var` and `ev`. -/
structure Num where
  var : String → U32
  ev : String → U32
  X : Set String
  K : Set String
  varInj : ∀ x ∈ X, ∀ y ∈ X, var x = var y → x = y
  evInj : ∀ x ∈ K, ∀ y ∈ K, ev x = ev y → x = y

variable (Q : Num)

/-- `w` gives the numbers of `X` the values that `v` gives the names. -/
def VR (v : Val (voc M E)) (w : Val S.voc) : Prop := ∀ x ∈ Q.X, w (Q.var x) = v x

/-- The structures have the same timestamps and the same events of `K`. -/
def SR (T : Str (voc M E).toSignature) (U : Str S.voc.toSignature) : Prop :=
  U.τ = T.τ ∧ ∀ i, ∀ n ∈ Q.K, ∀ args, HasA T i n args ↔ HasB U i (Q.ev n) args

noncomputable def toB (v : Val (voc M E)) : Val S.voc := fun y =>
  if h : ∃ x ∈ Q.X, Q.var x = y then v h.choose else none

noncomputable def toA (w : Val S.voc) : Val (voc M E) := fun x => if x ∈ Q.X then w (Q.var x) else none

variable {Q}

theorem vr_toB (v : Val (voc M E)) : VR Q v (toB (S := S) Q v) := by
  intro x hx
  have h : ∃ x' ∈ Q.X, Q.var x' = Q.var x := ⟨x, hx, rfl⟩
  unfold toB
  rw [dif_pos h, Q.varInj _ h.choose_spec.1 _ hx h.choose_spec.2]

theorem vr_toA (w : Val S.voc) : VR Q (toA (M := M) (E := E) Q w) w := by
  intro x hx; simp [toA, hx]

theorem vr_upd {v : Val (voc M E)} {w : Val S.voc} (h : VR Q v w) {x : String} (hx : x ∈ Q.X) (d : V) :
    VR Q (v.upd x d) (w.upd (Q.var x) d) := by
  intro y hy
  unfold Val.upd
  by_cases he : y = x
  · subst he; simp
  · have hn : Q.var y ≠ Q.var x := fun hh => he (Q.varInj _ hy _ hx hh)
    rw [Function.update_of_ne hn, Function.update_of_ne he]; exact h y hy

theorem vr_map {v : Val (voc M E)} {w : Val S.voc} (h : VR Q v w) {xs : List String} (hx : ∀ x ∈ xs, x ∈ Q.X) :
    (xs.map Q.var).map w = xs.map v := by
  rw [List.map_map]; exact List.map_congr_left fun x hm => h x (hx x hm)

theorem covers_iff {v : Val (voc M E)} {w : Val S.voc} (h : VR Q v w) {F : Set String} (hF : F ⊆ Q.X) :
    w.Covers (Q.var '' F) ↔ v.Covers F := by
  constructor
  · intro hc x hx; rw [← h x (hF hx)]; exact hc _ ⟨x, hx, rfl⟩
  · rintro hc _ ⟨x, hx, rfl⟩; rw [h x (hF hx)]; exact hc x hx

/-! ### Terms -/

/-- The terms have the same values, and the same variables up to the numbering. -/
structure RTs (Q : Num) (ts : List (Term (voc M E))) (us : List (Term S.voc)) : Prop where
  val : ∀ v w, VR Q v w → Term.evalList w us = Term.evalList v ts
  vars : Term.varsList us = Q.var '' Term.varsList ts
  sub : Term.varsList ts ⊆ Q.X

theorem evalList_length {Voc : Vocabulary} {v : Val Voc} : ∀ {ts : List (Term Voc)} {ds}, Term.evalList v ts = some ds →
    ds.length = ts.length
  | [], ds, h => by simp only [Term.evalList, Option.some.injEq] at h; subst h; rfl
  | t :: ts, ds, h => by
    simp only [Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨d, -, ds', h', rfl⟩ := h
    simp [evalList_length h']

/-! ### Formulas -/

/-- **The formulas are the same** up to the numbering. -/
inductive RF (Q : Num) : UFormula (voc M E) → UFormula S.voc → Prop
  | top : RF Q .top .top
  | pred {n ts us} (e : {e // e ∈ E}) (he : e.1 = (n, ts.length)) (hn : n ∈ Q.K) (h : RTs Q ts us) :
      RF Q (.pred e ts) (.pred (Q.ev n) us)
  | eq {t u} (d : V) (h : RTs Q [t] [u]) : RF Q (.eq t d) (.eq u d)
  | neg {φ φ'} : RF Q φ φ' → RF Q (.neg φ) (.neg φ')
  | and {φ φ' ψ ψ'} : RF Q φ φ' → RF Q ψ ψ' → RF Q (.and φ ψ) (.and φ' ψ')
  | ex {x φ φ'} (hx : x ∈ Q.X) : RF Q φ φ' → RF Q (.ex x φ) (.ex (Q.var x) φ')
  | next {I φ φ'} : RF Q φ φ' → RF Q (.next I φ) (.next I φ')
  | prev {I φ φ'} : RF Q φ φ' → RF Q (.prev I φ) (.prev I φ')
  | since {I φ φ' ψ ψ'} : RF Q φ φ' → RF Q ψ ψ' → RF Q (.since I φ ψ) (.since I φ' ψ')
  | «until» {I φ φ' ψ ψ'} : RF Q φ φ' → RF Q ψ ψ' → RF Q (.«until» I φ ψ) (.«until» I φ' ψ')
  | letin {n xs φ φ' ψ ψ'} (e : {e // e ∈ E}) (he : e.1 = (n, xs.length)) (hn : n ∈ Q.K)
      (hι : S.ι (Q.ev n) = xs.length) (hxs : ∀ x ∈ xs, x ∈ Q.X) :
      RF Q φ φ' → RF Q ψ ψ' → RF Q (.letin e xs φ ψ) (.letin (Q.ev n) (xs.map Q.var) φ' ψ')
  | agg {ys ω ω' ss ss' gs φ φ'} (hys : ∀ x ∈ ys, x ∈ Q.X) (hgs : ∀ x ∈ gs, x ∈ Q.X)
      (hω : ∀ L y, AggVal (voc M E) ω L y ↔ AggVal S.voc ω' L y) (h : RTs Q ss ss') :
      RF Q φ φ' → RF Q (.agg ys ω ss gs φ) (.agg (ys.map Q.var) ω' ss' (gs.map Q.var) φ')

theorem vars_single {Voc : Vocabulary} (t : Term Voc) : Term.varsList [t] = Term.vars t := by
  simp [Term.varsList]

theorem image_list (xs : List String) : {y | y ∈ xs.map Q.var} = Q.var '' {x | x ∈ xs} := by
  ext y; simp

theorem rf_fv {φ : UFormula (voc M E)} {φ' : UFormula S.voc} (h : RF Q φ φ') :
    φ'.fv = Q.var '' φ.fv ∧ φ.fv ⊆ Q.X := by
  induction h with
  | top => simp [UFormula.fv]
  | pred e he hn h => exact ⟨h.vars, h.sub⟩
  | eq d h => have h1 := h.vars; have h2 := h.sub; rw [vars_single, vars_single] at h1; rw [vars_single] at h2; exact ⟨h1, h2⟩
  | neg _ ih | next _ ih | prev _ ih => exact ih
  | and _ _ i1 i2 | since _ _ i1 i2 | «until» _ _ i1 i2 =>
    exact ⟨by simp only [UFormula.fv, i1.1, i2.1, Set.image_union], Set.union_subset i1.2 i2.2⟩
  | @ex x φ φ' hx _ ih =>
    refine ⟨?_, fun y hy => ih.2 hy.1⟩
    simp only [UFormula.fv, ih.1]
    ext y; constructor
    · rintro ⟨⟨z, hz, rfl⟩, hne⟩
      exact ⟨z, ⟨hz, fun h => hne (by rw [Set.mem_singleton_iff.1 h]; rfl)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun h => hne (Q.varInj _ (ih.2 hz) _ hx h)⟩
  | letin e he hn hι hxs _ _ i1 i2 => exact i2
  | agg hys hgs hω h _ ih =>
    refine ⟨by simp only [UFormula.fv, Set.image_union, image_list], ?_⟩
    rintro x (hx | hx)
    · exact hgs x hx
    · exact hys x hx

theorem toA_toB {v : Val (voc M E)} (h : ∀ x, (v x).isSome → x ∈ Q.X) : toA Q (toB (S := S) Q v) = v := by
  funext x
  by_cases hx : x ∈ Q.X
  · rw [toA, if_pos hx]; exact vr_toB v x hx
  · rw [toA, if_neg hx]
    cases hv : v x with
    | none => rfl
    | some d => exact absurd (h x (by simp [hv])) hx

theorem toB_toA {w : Val S.voc} (h : ∀ y, (w y).isSome → ∃ x ∈ Q.X, Q.var x = y) :
    toB Q (toA (M := M) (E := E) Q w) = w := by
  funext y
  unfold toB
  split
  · rename_i hh
    rw [toA, if_pos hh.choose_spec.1, hh.choose_spec.2]
  · rename_i hh
    cases hv : w y with
    | none => rfl
    | some d => exact absurd (h y (by simp [hv])) hh

theorem agg_as {Voc : Vocabulary} (ω : Voc.Ω) (𝒢 : Set (Val Voc)) (ss : List (Term Voc)) (y : List (Option Voc.𝔻)) :
    (∃ hG : 𝒢.Finite, ∃ X : Multiset (Fin (Voc.ι' ω).1 → Voc.𝔻),
      X.map some = hG.toFinset.val.map (fun v' => (Term.evalList v' ss).bind (toVec _)) ∧
      ∃ z, (y.mapM id).bind (toVec _) = some z ∧ z ∈ Voc.ωhat ω X) ↔
    ∃ hG : 𝒢.Finite, AggVal Voc ω (hG.toFinset.val.map fun v' => Term.evalList v' ss) (y.mapM id) := by
  simp only [AggVal, Multiset.map_map, Function.comp_def]

theorem agg_iff {ys : List String} {ω : (voc M E).Ω} {ω' : S.voc.Ω} {ss ss' gs} {φ : UFormula (voc M E)}
    {φ' : UFormula S.voc} (hys : ∀ x ∈ ys, x ∈ Q.X) (hgs : ∀ x ∈ gs, x ∈ Q.X)
    (hω : ∀ L y, AggVal (voc M E) ω L y ↔ AggVal S.voc ω' L y) (h : RTs Q ss ss')
    (hfv : φ'.fv = Q.var '' φ.fv ∧ φ.fv ⊆ Q.X) {T : Str (voc M E).toSignature} {U : Str S.voc.toSignature}
    {i : ℕ} (ih : ∀ v w, VR Q v w → (φ.sat T v i ↔ φ'.sat U w i))
    {v : Val (voc M E)} {w : Val S.voc} (hv : VR Q v w) :
    (UFormula.agg ys ω ss gs φ).sat T v i ↔ (UFormula.agg (ys.map Q.var) ω' ss' (gs.map Q.var) φ').sat U w i := by
  have key : {w' : Val S.voc | (∀ y, (w' y).isSome ↔ y ∈ φ'.fv) ∧ (gs.map Q.var).map w' = (gs.map Q.var).map w ∧ φ'.sat U w' i} =
      toB Q '' {v' : Val (voc M E) | (∀ x, (v' x).isSome ↔ x ∈ φ.fv) ∧ gs.map v' = gs.map v ∧ φ.sat T v' i} := by
    ext w'; constructor
    · rintro ⟨h1, h2, h3⟩
      have hback : toB Q (toA (M := M) (E := E) Q w') = w' := toB_toA fun y hy => by
        have := (h1 y).1 hy; rw [hfv.1] at this
        obtain ⟨x, hx, rfl⟩ := this; exact ⟨x, hfv.2 hx, rfl⟩
      have hr : VR Q (toA (M := M) (E := E) Q w') w' := vr_toA w'
      refine ⟨toA Q w', ⟨fun x => ?_, ?_, (ih _ _ hr).2 h3⟩, hback⟩
      · by_cases hx : x ∈ Q.X
        · rw [← hr x hx, h1, hfv.1]
          constructor
          · rintro ⟨z, hz, he⟩; rw [← Q.varInj _ (hfv.2 hz) _ hx he]; exact hz
          · intro hz; exact ⟨x, hz, rfl⟩
        · simp only [toA, if_neg hx, Option.isSome_none, Bool.false_eq_true, false_iff]
          exact fun hh => hx (hfv.2 hh)
      · rw [← vr_map hr hgs, ← vr_map hv hgs]; exact h2
    · rintro ⟨v', ⟨h1, h2, h3⟩, rfl⟩
      have hr : VR Q v' (toB (S := S) Q v') := vr_toB v'
      refine ⟨fun y => ?_, ?_, (ih _ _ hr).1 h3⟩
      · rw [hfv.1]; constructor
        · intro hy
          have hex : ∃ x ∈ Q.X, Q.var x = y := by
            by_contra hn; simp [toB, hn] at hy
          obtain ⟨x, hx, rfl⟩ := hex
          rw [hr x hx] at hy; exact ⟨x, (h1 x).1 hy, rfl⟩
        · rintro ⟨x, hx, rfl⟩; rw [hr x (hfv.2 hx)]; exact (h1 x).2 hx
      · rw [vr_map hr hgs, vr_map hv hgs]; exact h2
  have hinj : Set.InjOn (toB (S := S) Q)
      {v' : Val (voc M E) | (∀ x, (v' x).isSome ↔ x ∈ φ.fv) ∧ gs.map v' = gs.map v ∧ φ.sat T v' i} := by
    intro a ha b hb hab
    rw [← toA_toB (S := S) (Q := Q) (v := a) (fun x hx => hfv.2 ((ha.1 x).1 hx)),
      ← toA_toB (S := S) (Q := Q) (v := b) (fun x hx => hfv.2 ((hb.1 x).1 hx)), hab]
  have hys' : (ys.map Q.var).map w = ys.map v := vr_map hv hys
  simp only [UFormula.sat]
  refine and_congr ?_ ?_
  · rw [key, Set.image_nonempty]
  · rw [agg_as (Voc := voc M E), agg_as (Voc := S.voc), hys']
    have hms : ∀ (hG : {v' : Val (voc M E) | (∀ x, (v' x).isSome ↔ x ∈ φ.fv) ∧ gs.map v' = gs.map v ∧ φ.sat T v' i}.Finite)
        (hG' : {w' : Val S.voc | (∀ y, (w' y).isSome ↔ y ∈ φ'.fv) ∧ (gs.map Q.var).map w' = (gs.map Q.var).map w ∧ φ'.sat U w' i}.Finite),
        hG'.toFinset.val.map (fun w' => Term.evalList w' ss') = hG.toFinset.val.map (fun v' => Term.evalList v' ss) := by
      intro hG hG'
      have : hG'.toFinset = hG.toFinset.image (toB (S := S) Q) := by
        apply Finset.coe_injective
        rw [Finset.coe_image, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]; exact key
      rw [this, Finset.image_val_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj), Multiset.map_map]
      exact Multiset.map_congr rfl fun v' _ => h.val _ _ (vr_toB v')
    constructor
    · rintro ⟨hG, hval⟩
      have hG' := hG.image (toB (S := S) Q)
      rw [← key] at hG'
      refine ⟨hG', ?_⟩
      rw [hms hG hG']; exact (hω _ _).1 hval
    · rintro ⟨hG', hval⟩
      have hG := hG'
      rw [key] at hG
      replace hG := hG.of_finite_image hinj
      refine ⟨hG, ?_⟩
      rw [hms hG hG'] at hval; exact (hω _ _).2 hval

/-- The events of a let are added alike. -/
theorem sr_extend {T : Str (voc M E).toSignature} {U : Str S.voc.toSignature} (hS : SR Q T U)
    {n : String} {xs : List String} {e : {e // e ∈ E}} (he : e.1 = (n, xs.length)) (hn : n ∈ Q.K)
    (hι : S.ι (Q.ev n) = xs.length) (hxs : ∀ x ∈ xs, x ∈ Q.X) {F : Set String} (hF : F ⊆ Q.X)
    {s : Val (voc M E) → ℕ → Prop} {s' : Val S.voc → ℕ → Prop} (ih : ∀ v w, VR Q v w → ∀ i, s v i ↔ s' w i) :
    SR Q (T.extend e xs F s) (U.extend (Q.ev n) (xs.map Q.var) (Q.var '' F) s') := by
  refine ⟨hS.1, fun i m hm args => ?_⟩
  have h0 := hS.2 i m hm args
  constructor
  · rintro ⟨ev, hev | ⟨hee, v, hc, hx, hs⟩, h1, h2⟩
    · obtain ⟨ev', h3, h4⟩ := h0.1 ⟨ev, hev, h1, h2⟩
      exact ⟨ev', .inl h3, h4⟩
    · have hmn : m = n := by rw [← h1, hee, he]
      subst hmn
      have hr : VR Q v (toB (S := S) Q v) := vr_toB v
      have hx' : (xs.map Q.var).map (toB (S := S) Q v) = args.map some := by rw [vr_map hr hxs, hx, h2]
      have hlen : args.length = S.ι (Q.ev m) := by
        rw [hι]; have := congrArg List.length hx'; simpa using this.symm
      exact ⟨⟨Q.ev m, args, hlen⟩, .inr ⟨rfl, _, (covers_iff hr hF).2 hc, hx', (ih _ _ hr i).1 hs⟩, rfl, rfl⟩
  · rintro ⟨ev, hev | ⟨hee, w, hc, hx, hs⟩, h1, h2⟩
    · obtain ⟨ev', h3, h4⟩ := h0.2 ⟨ev, hev, h1, h2⟩
      exact ⟨ev', .inl h3, h4⟩
    · have hmn : m = n := Q.evInj _ hm _ hn (h1.symm.trans hee)
      subst hmn
      have hr : VR Q (toA (M := M) (E := E) Q w) w := vr_toA w
      have hx' : xs.map (toA (M := M) (E := E) Q w) = args.map some := by rw [← vr_map hr hxs, hx, h2]
      have hlen : args.length = e.1.2 := by
        rw [he]; have := congrArg List.length hx'; simpa using this.symm
      exact ⟨⟨e, args, hlen⟩, .inr ⟨rfl, _, (covers_iff hr hF).1 hc, hx', (ih _ _ hr i).2 hs⟩, by rw [he], rfl⟩

/-- **Related formulas hold alike** on related structures. -/
theorem rf_sat {φ : UFormula (voc M E)} {φ' : UFormula S.voc} (h : RF Q φ φ') :
    ∀ {T : Str (voc M E).toSignature} {U : Str S.voc.toSignature}, SR Q T U →
      ∀ (v : Val (voc M E)) (w : Val S.voc), VR Q v w → ∀ i, φ.sat T v i ↔ φ'.sat U w i := by
  induction h with
  | top => intros; exact Iff.rfl
  | @pred n ts us e he hn h =>
    intro T U hS v w hv i
    simp only [UFormula.sat, h.val v w hv]
    refine exists_congr fun ds => and_congr_right fun hds => ?_
    have := hS.2 i n hn ds
    constructor
    · rintro ⟨ev, hev, h1, h2⟩; exact this.1 ⟨ev, hev, by rw [h1, he], h2⟩
    · intro hh
      obtain ⟨ev, hev, h1, h2⟩ := this.2 hh
      refine ⟨ev, hev, Subtype.ext (Prod.ext (by rw [h1, he]) ?_), h2⟩
      rw [he]
      have h3 := ev.arity
      rw [h2, evalList_length hds] at h3
      exact h3.symm
  | @eq t u d h =>
    intro T U hS v w hv i
    have := h.val v w hv
    simp only [Term.evalList, Option.bind_eq_bind, Option.pure_def] at this
    have h2 : Term.eval w u = Term.eval v t := by
      revert this
      cases Term.eval w u <;> cases Term.eval v t <;> simp
    simp only [UFormula.sat, h2]
  | neg _ ih => intro T U hS v w hv i; simp only [UFormula.sat, ih hS v w hv i]
  | and _ _ i1 i2 => intro T U hS v w hv i; simp only [UFormula.sat, i1 hS v w hv i, i2 hS v w hv i]
  | ex hx _ ih =>
    intro T U hS v w hv i
    simp only [UFormula.sat]
    exact exists_congr fun d => ih hS _ _ (vr_upd hv hx d) i
  | next _ ih | prev _ ih => intro T U hS v w hv i; simp only [UFormula.sat, ih hS v w hv, hS.1]
  | since _ _ i1 i2 | «until» _ _ i1 i2 =>
    intro T U hS v w hv i; simp only [UFormula.sat, i1 hS v w hv, i2 hS v w hv, hS.1]
  | letin e he hn hι hxs h1 _ i1 i2 =>
    intro T U hS v w hv i
    simp only [UFormula.sat]
    rw [(rf_fv h1).1]
    exact i2 (sr_extend hS he hn hι hxs (rf_fv h1).2 fun v w hv i => i1 hS v w hv i) v w hv i
  | agg hys hgs hω h h1 ih =>
    intro T U hS v w hv i
    exact agg_iff hys hgs hω h (rf_fv h1) (fun v w hv => ih hS v w hv i) hv

end EnfflashVerified.Gen
