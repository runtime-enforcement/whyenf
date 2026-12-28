/-
  **Formulas by names and by numbers hold alike**: `RF Q` relates a formula over the named
  vocabulary (`Gen.voc`, `Spec/Tool.lean`) with one over the numbers of a semantics `S`; related formulas
  hold alike on structures with the same events up to the numbering `Q` (`rf_sat`).
-/
import Spec.Alg
import Spec.MFOTL

namespace EnfflashVerified.Gen
open Named Aeneas Aeneas.Std EnfflashCore
open Draft (Vocabulary Term Formula Str)
open Classical

variable {V : Type} [Vals V]

variable {M : Meaning V} {E : Finset (String × ℕ)} {S : Sem V}

/-- A structure of the named vocabulary has the event `n(args)` at `i`. -/
def HasA (T : Str (voc M E)) (i : ℕ) (n : String) (args : List V) : Prop :=
  ∃ ev ∈ T.D i, ev.1.1 = (n, args.length) ∧ ev.2 = args

def HasB (T : Str S.voc) (i : ℕ) (p : U32) (args : List V) : Prop := (p, args) ∈ T.D i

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
def VR (v : String → V) (w : U32 → V) : Prop := ∀ x ∈ Q.X, w (Q.var x) = v x

/-- The structures have the same timestamps and the same events of `K`. -/
def SR (T : Str (voc M E)) (U : Str S.voc) : Prop :=
  U.τ = T.τ ∧ ∀ i, ∀ n ∈ Q.K, ∀ args, HasA T i n args ↔ HasB U i (Q.ev n) args

/-- `v` by numbers on `F`, and `w` elsewhere. -/
noncomputable def toB (F : Set String) (w : U32 → V) (v : String → V) : U32 → V := fun y =>
  if h : ∃ x ∈ F, Q.var x = y then v h.choose else w y

/-- `w` by names on `F`, and `v` elsewhere. -/
noncomputable def toA (F : Set String) (v : String → V) (w : U32 → V) : String → V := fun x => if x ∈ F then w (Q.var x) else v x

variable {Q}

theorem toB_var {F : Set String} (hF : F ⊆ Q.X) (w : U32 → V) (v : String → V) {x : String} (hx : x ∈ F) :
    toB Q F w v (Q.var x) = v x := by
  have h : ∃ x' ∈ F, Q.var x' = Q.var x := ⟨x, hx, rfl⟩
  unfold toB
  rw [dif_pos h, Q.varInj _ (hF h.choose_spec.1) _ (hF hx) h.choose_spec.2]

theorem vr_toB (w : U32 → V) (v : String → V) : VR Q v (toB Q Q.X w v) := fun _ hx => toB_var subset_rfl w v hx

theorem vr_toA (v : String → V) (w : U32 → V) : VR Q (toA Q Q.X v w) w := fun x hx => by simp [toA, hx]

theorem vr_upd {v : String → V} {w : U32 → V} (h : VR Q v w) {x : String} (hx : x ∈ Q.X) (d : V) :
    VR Q (Function.update v x d) (Function.update w (Q.var x) d) := by
  intro y hy
  by_cases he : y = x
  · subst he; simp
  · have hn : Q.var y ≠ Q.var x := fun hh => he (Q.varInj _ hy _ hx hh)
    rw [Function.update_of_ne hn, Function.update_of_ne he]; exact h y hy

theorem vr_map {v : String → V} {w : U32 → V} (h : VR Q v w) {xs : List String} (hx : ∀ x ∈ xs, x ∈ Q.X) :
    (xs.map Q.var).map w = xs.map v := by
  rw [List.map_map]; exact List.map_congr_left fun x hm => h x (hx x hm)

/-! ### Terms -/

/-- The terms have the same values, and the same variables up to the numbering. -/
structure RTs (Q : Num) (ts : List (Term (voc M E).toNames)) (us : List (Term S.voc.toNames)) : Prop where
  val : ∀ v w, VR Q v w → us.map (Term.eval S.voc w) = ts.map (Term.eval (voc M E) v)
  vars : Term.varsList (Voc := S.voc) us = Q.var '' Term.varsList (Voc := voc M E) ts
  sub : Term.varsList (Voc := voc M E) ts ⊆ Q.X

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
      (hω : ∀ L : Multiset (List V), (∀ r ∈ L, r.length = ss.length) → ∀ y,
        y ∈ (voc M E).ωhat ω ys.length L ↔ y ∈ S.ωhat ω' ys.length L) (h : RTs Q ss ss') :
      RF Q φ φ' → RF Q (.agg ys ω ss gs φ) (.agg (ys.map Q.var) ω' ss' (gs.map Q.var) φ')

theorem vars_single {Voc : Vocabulary} (t : Term Voc.toNames) : Term.varsList (Voc := Voc) [t] = Term.vars Voc t := by
  simp [Term.varsList]

theorem image_list (xs : List String) : {y | y ∈ xs.map Q.var} = Q.var '' {x | x ∈ xs} := by
  ext y; simp

theorem rf_fv {φ : UFormula (voc M E)} {φ' : UFormula S.voc} (h : RF Q φ φ') :
    Formula.fv (V := S.voc) φ' = Q.var '' Formula.fv (V := voc M E) φ ∧ Formula.fv (V := voc M E) φ ⊆ Q.X := by
  induction h with
  | top => simp [Formula.fv]
  | pred e he hn h => exact ⟨h.vars, h.sub⟩
  | eq d h => have h1 := h.vars; have h2 := h.sub; rw [vars_single, vars_single] at h1; rw [vars_single] at h2; exact ⟨h1, h2⟩
  | neg _ ih | next _ ih | prev _ ih => exact ih
  | and _ _ i1 i2 | since _ _ i1 i2 | «until» _ _ i1 i2 =>
    exact ⟨by simp only [Formula.fv, i1.1, i2.1, Set.image_union], Set.union_subset i1.2 i2.2⟩
  | @ex x φ φ' hx _ ih =>
    refine ⟨?_, fun y hy => ih.2 hy.1⟩
    simp only [Formula.fv, ih.1]
    ext y; constructor
    · rintro ⟨⟨z, hz, rfl⟩, hne⟩
      exact ⟨z, ⟨hz, fun h => hne (by rw [Set.mem_singleton_iff.1 h]; rfl)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun h => hne (Q.varInj _ (ih.2 hz) _ hx h)⟩
  | letin e he hn hι hxs _ _ i1 i2 => exact i2
  | agg hys hgs hω h _ ih =>
    refine ⟨by simp only [Formula.fv, Set.image_union, image_list], ?_⟩
    rintro x (hx | hx)
    · exact hgs x hx
    · exact hys x hx

/-- The solutions of the body of an aggregation (`𝒢` in `Draft.Formula.sat`). -/
def Sols {Voc : Vocabulary} (s : (Voc.𝕍 → Voc.𝔻) → Prop) (gs : List Voc.𝕍) (F : Set Voc.𝕍) (v : Voc.𝕍 → Voc.𝔻) :
    Set (Voc.𝕍 → Voc.𝔻) := {v' | s v' ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ F, v' x = v x}

theorem sat_agg {Voc : Vocabulary} {ys gs : List Voc.𝕍} {ω : Voc.Ω} {ts : List (Term Voc.toNames)} {φ : UFormula Voc}
    {σ : Str Voc} {v : Voc.𝕍 → Voc.𝔻} {i : ℕ} : Formula.sat (.agg ys ω ts gs φ) σ v i ↔
      (∀ x ∈ gs, x ∈ φ.fv) ∧ Term.varsList (Voc := Voc) ts ⊆ φ.fv ∧ (Sols (φ.sat σ · i) gs φ.fv v).Nonempty ∧
        ∃ fin : (Sols (φ.sat σ · i) gs φ.fv v).Finite,
          ys.map v ∈ Voc.ωhat ω ys.length (fin.toFinset.val.map fun v' => ts.map (Term.eval Voc v')) := by
  simp only [Formula.sat]
  refine and_congr Iff.rfl (and_congr ⟨fun h x ⟨t, ht, hx⟩ => h t ht hx, fun h t ht x hx => h ⟨t, ht, hx⟩⟩ Iff.rfl)

section
variable {F : Set String} (hF : F ⊆ Q.X) {gs : List String} (hgs : ∀ x ∈ gs, x ∈ F) {s : (String → V) → Prop} {s' : (U32 → V) → Prop}
  (ih : ∀ v w, VR Q v w → (s v ↔ s' w)) {v : String → V} {w : U32 → V} (hv : VR Q v w)
include hF hv

theorem vr_sols {v' : String → V} (h : ∀ x ∉ F, v' x = v x) : VR Q v' (toB Q F w v') := fun x hx => by
  by_cases hxF : x ∈ F
  · exact toB_var hF w v' hxF
  · have hn : ¬ ∃ x' ∈ F, Q.var x' = Q.var x := fun ⟨x', h1, h2⟩ => hxF (Q.varInj _ (hF h1) _ hx h2 ▸ h1)
    rw [toB, dif_neg hn, hv x hx, h x hxF]

omit hv in
theorem toA_toB {v' : String → V} (h : ∀ x ∉ F, v' x = v x) : toA Q F v (toB Q F w v') = v' := funext fun x => by
  by_cases hx : x ∈ F
  · rw [toA, if_pos hx, toB_var hF w v' hx]
  · rw [toA, if_neg hx, h x hx]

include hgs ih

/-- The solutions by numbers are those by names. -/
theorem sols_eq : Sols (Voc := S.voc) s' (gs.map Q.var) (Q.var '' F) w = toB Q F w '' Sols (Voc := voc M E) s gs F v := by
  ext w'; constructor
  · rintro ⟨h1, h2, h3⟩
    have hr : VR Q (toA Q F v w') w' := fun x hx => by
      by_cases hxF : x ∈ F
      · rw [toA, if_pos hxF]
      · rw [toA, if_neg hxF, ← hv x hx]
        exact h3 _ fun ⟨x', h1, h2⟩ => hxF (Q.varInj _ (hF h1) _ hx h2 ▸ h1)
    refine ⟨toA Q F v w', ⟨(ih _ _ hr).2 h1, fun x hx => ?_, fun x hx => if_neg hx⟩, funext fun y => ?_⟩
    · rw [← hr x (hF (hgs x hx)), h2 _ (List.mem_map_of_mem hx), hv x (hF (hgs x hx))]
    · by_cases hy : ∃ x ∈ F, Q.var x = y
      · obtain ⟨x, hx, rfl⟩ := hy; rw [toB_var hF _ _ hx, toA, if_pos hx]
      · rw [toB, dif_neg hy]; exact (h3 y fun ⟨x, h1, h2⟩ => hy ⟨x, h1, h2⟩).symm
  · rintro ⟨v', ⟨h1, h2, h3⟩, rfl⟩
    have hr := vr_sols hF hv h3
    refine ⟨(ih _ _ hr).1 h1, fun y hy => ?_, fun y hy => dif_neg fun ⟨x, h1, h2⟩ => hy ⟨x, h1, h2⟩⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [toB_var hF _ _ (hgs x hx), h2 x hx, hv x (hF (hgs x hx))]

end

theorem agg_iff {ys : List String} {ω : (voc M E).Ω} {ω' : S.voc.Ω} {ss ss' gs} {φ : UFormula (voc M E)}
    {φ' : UFormula S.voc} (hys : ∀ x ∈ ys, x ∈ Q.X) (hgs : ∀ x ∈ gs, x ∈ Q.X)
    (hω : ∀ L : Multiset (List V), (∀ r ∈ L, r.length = ss.length) → ∀ y,
      y ∈ (voc M E).ωhat ω ys.length L ↔ y ∈ S.ωhat ω' ys.length L) (h : RTs Q ss ss')
    (hfv : Formula.fv (V := S.voc) φ' = Q.var '' Formula.fv (V := voc M E) φ ∧ Formula.fv (V := voc M E) φ ⊆ Q.X)
    {T : Str (voc M E)} {U : Str S.voc} {i : ℕ} (ih : ∀ v w, VR Q v w → (Formula.sat (V := voc M E) φ T v i ↔ Formula.sat (V := S.voc) φ' U w i))
    {v : String → V} {w : U32 → V} (hv : VR Q v w) :
    Formula.sat (V := voc M E) (.agg ys ω ss gs φ) T v i ↔
      Formula.sat (V := S.voc) (.agg (ys.map Q.var) ω' ss' (gs.map Q.var) φ') U w i := by
  have him : ∀ {A : Set String}, A ⊆ Q.X → (Q.var '' A ⊆ Q.var '' Formula.fv (V := voc M E) φ ↔ A ⊆ Formula.fv (V := voc M E) φ) :=
    fun hA => ⟨fun h x hx => by
      obtain ⟨y, hy, he⟩ := h ⟨x, hx, rfl⟩
      exact Q.varInj _ (hfv.2 hy) _ (hA hx) he ▸ hy, Set.image_mono⟩
  have h1 : (∀ x ∈ gs.map Q.var, x ∈ Q.var '' Formula.fv (V := voc M E) φ) ↔ ∀ x ∈ gs, x ∈ Formula.fv (V := voc M E) φ := by
    have := him (A := {x | x ∈ gs}) hgs
    rwa [← image_list] at this
  rw [sat_agg, sat_agg, h.vars, hfv.1, h1, him h.sub, vr_map hv hys, List.length_map]
  refine and_congr_right fun hg => and_congr_right fun _ => ?_
  have key := sols_eq (M := M) (E := E) (S := S) hfv.2 hg ih hv
  have hinj : Set.InjOn (toB Q (Formula.fv (V := voc M E) φ) w)
      (Sols (Voc := voc M E) (Formula.sat (V := voc M E) φ T · i) gs (Formula.fv (V := voc M E) φ) v) :=
    fun a ha b hb hab => by
      rw [← toA_toB (w := w) hfv.2 ha.2.2, ← toA_toB (w := w) hfv.2 hb.2.2, hab]
  refine and_congr (by rw [key, Set.image_nonempty]) ?_
  have hms : ∀ (hG : (Sols (Voc := voc M E) (Formula.sat (V := voc M E) φ T · i) gs (Formula.fv (V := voc M E) φ) v).Finite)
      (hG' : (Sols (Voc := S.voc) (Formula.sat (V := S.voc) φ' U · i) (gs.map Q.var) (Q.var '' Formula.fv (V := voc M E) φ) w).Finite),
      hG'.toFinset.val.map (fun w' => ss'.map (Term.eval S.voc w')) = hG.toFinset.val.map (fun v' => ss.map (Term.eval (voc M E) v')) := by
    intro hG hG'
    have : hG'.toFinset = hG.toFinset.image (toB Q (Formula.fv (V := voc M E) φ) w) := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]; exact key
    rw [this, Finset.image_val_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj), Multiset.map_map]
    refine Multiset.map_congr rfl fun v' hv' => h.val _ _ (vr_sols hfv.2 hv ?_)
    exact ((Set.Finite.mem_toFinset _).1 (Finset.mem_def.2 hv')).2.2
  have hlen : ∀ (hG : (Sols (Voc := voc M E) (Formula.sat (V := voc M E) φ T · i) gs (Formula.fv (V := voc M E) φ) v).Finite),
      ∀ r ∈ hG.toFinset.val.map (fun v' => ss.map (Term.eval (voc M E) v')), r.length = ss.length := by
    intro hG r hr; obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 hr; simp
  constructor
  · rintro ⟨hG, hval⟩
    have hG' := hG.image (toB Q (Formula.fv (V := voc M E) φ) w)
    rw [← key] at hG'
    exact ⟨hG', by rw [hms hG hG']; exact (hω _ (hlen hG) _).1 hval⟩
  · rintro ⟨hG', hval⟩
    have hG := hG'
    rw [key] at hG
    replace hG := hG.of_finite_image hinj
    exact ⟨hG, by rw [hms hG hG'] at hval; exact (hω _ (hlen hG) _).2 hval⟩

/-- The events of a let are added alike. -/
theorem sr_extend {T : Str (voc M E)} {U : Str S.voc} (hS : SR Q T U)
    {n : String} {xs : List String} {e : {e // e ∈ E}} (he : e.1 = (n, xs.length)) (hn : n ∈ Q.K)
    (hxs : ∀ x ∈ xs, x ∈ Q.X)
    {s : (String → V) → ℕ → Prop} {s' : (U32 → V) → ℕ → Prop} (ih : ∀ v w, VR Q v w → ∀ i, s v i ↔ s' w i) :
    SR Q (M := M) (E := E) (S := S) ⟨T.τ, fun j => T.D j ∪ {ev | ∃ v', ev = (e, xs.map v') ∧ s v' j}⟩
      ⟨U.τ, fun j => U.D j ∪ {ev | ∃ w', ev = (Q.ev n, (xs.map Q.var).map w') ∧ s' w' j}⟩ := by
  refine ⟨hS.1, fun i m hm args => ?_⟩
  have h0 := hS.2 i m hm args
  constructor
  · rintro ⟨ev, hev | ⟨v, rfl, hs⟩, h1, h2⟩
    · exact .inl (h0.1 ⟨ev, hev, h1, h2⟩)
    · simp only at h1 h2
      cases (congrArg Prod.fst h1).symm.trans (congrArg Prod.fst he)
      have hr : VR Q v (toB Q Q.X (fun _ => Vals.of (.int 0)) v) := vr_toB _ v
      exact .inr ⟨_, by rw [vr_map hr hxs, h2], (ih _ _ hr i).1 hs⟩
  · rintro (hev | ⟨w, hw, hs⟩)
    · obtain ⟨ev, h1, h2⟩ := h0.2 hev; exact ⟨ev, .inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hw
      cases Q.evInj _ hm _ hn h1
      have hr : VR Q (toA Q Q.X (fun _ => Vals.of (.int 0)) w) w := vr_toA _ w
      rw [vr_map hr hxs] at h2
      exact ⟨_, .inr ⟨_, rfl, (ih _ _ hr i).2 hs⟩, by rw [h2]; simpa using he, h2.symm⟩

/-- **Related formulas hold alike** on related structures. -/
theorem rf_sat {φ : UFormula (voc M E)} {φ' : UFormula S.voc} (h : RF Q φ φ') :
    ∀ {T : Str (voc M E)} {U : Str S.voc}, SR Q T U →
      ∀ (v : String → V) (w : U32 → V), VR Q v w → ∀ i, Formula.sat (V := voc M E) φ T v i ↔ Formula.sat (V := S.voc) φ' U w i := by
  induction h with
  | top => intros; exact Iff.rfl
  | @pred n ts us e he hn h =>
    intro T U hS v w hv i
    simp only [Formula.sat]
    rw [h.val v w hv]
    refine Iff.trans ⟨fun hh => ⟨_, hh, by simpa using he, rfl⟩, ?_⟩ (hS.2 i n hn _)
    rintro ⟨⟨e', args⟩, hev, h1, h2⟩
    cases h2
    have : e' = e := Subtype.ext (h1.trans (by simpa using he.symm))
    exact this ▸ hev
  | @eq t u d h =>
    intro T U hS v w hv i
    have := h.val v w hv
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
    simp only [Formula.sat, this]; exact Iff.rfl
  | neg _ ih => intro T U hS v w hv i; simp only [Formula.sat, ih hS v w hv i]
  | and _ _ i1 i2 => intro T U hS v w hv i; simp only [Formula.sat, i1 hS v w hv i, i2 hS v w hv i]
  | ex hx _ ih =>
    intro T U hS v w hv i
    simp only [Formula.sat]
    exact exists_congr fun d => ih hS _ _ (vr_upd hv hx d) i
  | next _ ih | prev _ ih => intro T U hS v w hv i; simp only [Formula.sat, ih hS v w hv, hS.1]
  | since _ _ i1 i2 | «until» _ _ i1 i2 =>
    intro T U hS v w hv i; simp only [Formula.sat, i1 hS v w hv, i2 hS v w hv, hS.1]
  | letin e he hn hι hxs h1 _ i1 i2 =>
    intro T U hS v w hv i
    simp only [Formula.sat]
    exact i2 (sr_extend hS he hn hxs fun v w hv i => i1 hS v w hv i) v w hv i
  | agg hys hgs hω h h1 ih =>
    intro T U hS v w hv i
    exact agg_iff hys hgs hω h (rf_fv h1) (fun v w hv => ih hS v w hv i) hv

end EnfflashVerified.Gen
