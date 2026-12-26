/-
  The new logic and today's: a closed formula of the new specification means what today's formula that it
  is translated into means (`Bridge.sat_iff`). The conditions of the translation (`Bridge.Tr`) are all that is needed
  of an accepted policy.
-/
import trusted.Spec.Tool
import Spec.Tool
import Proof.New.Value

namespace EnfflashVerified.Bridge
open Aeneas Aeneas.Std
open Named (utf8)

/-- The name of today's aggregation operator. -/
def opName : Efc.Core.Operator → String
  | .builtin .sum => "SUM" | .builtin .avg => "AVG" | .builtin .med => "MED" | .builtin .cnt => "CNT"
  | .builtin .min => "MIN" | .builtin .max => "MAX" | .builtin .std => "STD" | .python f => f

/-- The new meaning as a meaning of today, where `ar` gives the number of arguments of each function. -/
noncomputable def gen (M : Meaning) (ar : String → ℕ) : Gen.Meaning Value where
  arity := ar
  fn f := M.fn (str f)
  agg op _ m S := by
    classical
    exact (M.agg (str (opName op)) m (S.map List.ofFn)).preimage List.ofFn (List.ofFn_injective.injOn)

theorem mem_agg {M : Meaning} {ar : String → ℕ} {op : Efc.Core.Operator} {n m : ℕ} {S : Multiset (Fin n → Value)}
    {y : Fin m → Value} : y ∈ (gen M ar).agg op n m S ↔ List.ofFn y ∈ M.agg (str (opName op)) m (S.map List.ofFn) := by
  simp only [gen, Finset.mem_preimage]

variable (M : Meaning) (N : String → ℕ) (E : Finset (String × ℕ))

/-- Today's vocabulary, on the new values and with the new meaning. -/
noncomputable abbrev voc : Paper.Vocabulary := Gen.voc (gen M N) E

/-! ## The translation -/

mutual
/-- `t` is today's `t'`: functions have their numbers of arguments. -/
inductive TrT : Term → Paper.Term (voc M N E) → Prop
  | var (x) : TrT (.var x) (.var x)
  | const (c) : TrT (.const c) (.const c.value)
  | app {f : String} {ts ts'} (hn : ts.length = N f) (h : TrTs ts ts') : TrT (.app f ts) (.app f ts')
inductive TrTs : List Term → List (Paper.Term (voc M N E)) → Prop
  | nil : TrTs [] []
  | cons {t t' ts ts'} (h : TrT t t') (hs : TrTs ts ts') : TrTs (t :: ts) (t' :: ts')
end

/-- The name `s` fits in memory. -/
def Fits (s : String) : Prop := (utf8 s).length ≤ Usize.max

theorem str_val {s : String} (h : Fits s) : (str s).val = utf8 s := by
  unfold str; exact (congrArg _ (dif_pos h)).trans (alloc.vec.Vec.from_val _ _)

/-- `φ` is today's `φ'`. -/
inductive Tr : MFOTL → UFormula (voc M N E) → Prop
  | top : Tr .top .top
  | pred {e : {e // e ∈ E}} {ts ts'} (he : Fits e.1.1) (hn : ts.length = e.1.2) (h : TrTs M N E ts ts') :
      Tr (.pred e.1.1 ts) (.pred e ts')
  | neg {φ φ'} (h : Tr φ φ') : Tr (.neg φ) (.neg φ')
  | and {φ φ' ψ ψ'} (h : Tr φ φ') (h' : Tr ψ ψ') : Tr (.and φ ψ) (.and φ' ψ')
  | ex {x φ φ'} (h : Tr φ φ') : Tr (.ex x φ) (.ex x φ')
  | next {I I' φ φ'} (hI : ∀ n, n ∈ I ↔ n ∈ I') (h : Tr φ φ') : Tr (.next I φ) (.next I' φ')
  | prev {I I' φ φ'} (hI : ∀ n, n ∈ I ↔ n ∈ I') (h : Tr φ φ') : Tr (.prev I φ) (.prev I' φ')
  | since {I I' φ φ' ψ ψ'} (hI : ∀ n, n ∈ I ↔ n ∈ I') (h : Tr φ φ') (h' : Tr ψ ψ') :
      Tr (.since I φ ψ) (.since I' φ' ψ')
  | «until» {I I' φ φ' ψ ψ'} (hI : ∀ n, n ∈ I ↔ n ∈ I') (h : Tr φ φ') (h' : Tr ψ ψ') :
      Tr (.until I φ ψ) (.until I' φ' ψ')
  | letin {e : {e // e ∈ E}} {xs φ φ' ψ ψ'} (he : Fits e.1.1) (hn : xs.length = e.1.2)
      (hm : xs.length ≤ Usize.max) (h : Tr φ φ') (h' : Tr ψ ψ') : Tr (.letin e.1.1 xs φ ψ) (.letin e xs φ' ψ')
  | agg {ys} {op : Efc.Core.Operator} {ts ts' gs φ φ'} (hg : ∀ x ∈ gs, x ∈ φ.fv) (ht : ∀ t ∈ ts, t.vars ⊆ φ.fv)
      (hs : TrTs M N E ts ts') (h : Tr φ φ') :
      Tr (.agg ys (opName op) ts gs φ) (.agg ys (op, ts.length, ys.length) ts' gs φ')
  | eq {t t' c} (h : TrT M N E t t') : Tr (.eq t c) (.eq t' c.value)
  | note {s φ φ'} (h : Tr φ φ') : Tr (.note s φ) φ'

variable {M N E}

/-! ## Terms -/

/-- The partial `w` gives what `v` gives, on `X`. -/
def Agree (X : Set String) (v : String → Value) (w : Paper.Val (voc M N E)) : Prop := ∀ x ∈ X, w x = some (v x)

theorem Agree.mono {X Y : Set String} {v} {w : Paper.Val (voc M N E)} (h : Agree Y v w) (hX : X ⊆ Y) : Agree X v w :=
  fun x hx => h x (hX hx)

mutual
theorem TrT.vars : ∀ {t : Term} {t'}, TrT M N E t t' → t'.vars = t.vars
  | _, _, .var x => by simp [Paper.Term.vars, Term.vars]
  | _, _, .const c => by simp [Paper.Term.vars, Term.vars]
  | _, _, .app hn h => by
    rw [Paper.Term.vars, h.vars, Term.vars]; ext x; simp
theorem TrTs.vars : ∀ {ts : List Term} {ts'}, TrTs M N E ts ts' →
    Paper.Term.varsList ts' = {x | ∃ t ∈ ts, x ∈ t.vars}
  | _, _, .nil => by simp [Paper.Term.varsList]
  | _, _, .cons h hs => by rw [Paper.Term.varsList, h.vars, hs.vars]; ext x; simp
end

mutual
theorem TrT.eval {v : String → Value} {w : Paper.Val (voc M N E)} : ∀ {t : Term} {t'}, TrT M N E t t' →
    Agree t.vars v w → t'.eval w = some (t.eval M v)
  | _, _, .var x, h => by
    simpa [Paper.Term.eval, Term.eval] using h x (by simp [Term.vars])
  | _, _, .const c, _ => by simp [Paper.Term.eval, Term.eval]
  | _, _, .app (f := f) (ts := ts) hn h, ha => by
    have h1 := h.eval (v := v) (w := w) (fun x hx => ha x (by rw [Term.vars]; simpa using hx))
    have hl : (ts.map (Term.eval M v)).length = (gen M N).arity f := by simpa [gen] using hn
    rw [Paper.Term.eval, h1, Term.eval]
    simp only [Option.bind_eq_bind, Option.bind_some, Paper.toVec, hl, dif_pos, Option.pure_def]
    show some (M.fn _ _) = _
    congr 2
    apply List.ext_getElem <;> simp [hn, gen]
theorem TrTs.eval {v : String → Value} {w : Paper.Val (voc M N E)} : ∀ {ts : List Term} {ts'}, TrTs M N E ts ts' →
    Agree {x | ∃ t ∈ ts, x ∈ t.vars} v w → Paper.Term.evalList w ts' = some (ts.map (Term.eval M v))
  | _, _, .nil, _ => by simp [Paper.Term.evalList]
  | _, _, .cons h hs, ha => by
    rw [Paper.Term.evalList, h.eval (ha.mono fun x hx => ⟨_, by simp, hx⟩),
      hs.eval (ha.mono fun x ⟨t, ht, hx⟩ => ⟨t, by simp [ht], hx⟩)]
    simp
end

/-! ## Formulas -/

theorem Tr.fv {φ : MFOTL} {φ'} (h : Tr M N E φ φ') : φ'.fv = φ.fv := by
  induction h with
  | top => rfl
  | pred _ _ h => simpa [UFormula.fv, MFOTL.fv] using h.vars
  | eq h => simpa [UFormula.fv, MFOTL.fv] using h.vars
  | _ => simp_all [UFormula.fv, MFOTL.fv]

/-- Today's databases of a trace: the events of `E`, with their numbers of arguments. -/
def dbs (E : Finset (String × ℕ)) (D : ℕ → Set Event) (i : ℕ) : Paper.DB (voc M N E).toSignature :=
  {ev | ∃ ev' ∈ D i, ev'.1.val = utf8 ev.e.1.1 ∧ ev'.2.val = ev.args}

theorem utf8_inj {s s' : String} (h : utf8 s = utf8 s') : s = s' := by
  have h1 : s.toByteArray.data.toList = s'.toByteArray.data.toList := by
    refine List.map_injective_iff.2 (fun a b hab => ?_) h
    have := congrArg UScalar.val hab
    simpa [u8, UScalar.ofNatCore, UScalar.val, UInt8.toNat_inj] using this
  exact String.toByteArray_inj.1 <| ByteArray.ext (Array.ext' h1)

theorem sat_iff {φ : MFOTL} {φ'} (h : Tr M N E φ φ') : ∀ (σ : Trace) (σ' : Paper.Str (voc M N E).toSignature)
    (_ : σ'.τ = σ.τ) (_ : σ'.D = dbs E σ.D) (v : String → Value) (w : Paper.Val (voc M N E)) (i : ℕ),
    Agree φ.fv v w → (φ'.sat σ' w i ↔ φ.sat M σ v i) := by
  induction h with
  | top => intros; simp [UFormula.sat, MFOTL.sat]
  | @pred e ts ts' he hn h =>
    intro σ σ' hτ hD v w i hv
    simp only [UFormula.sat, MFOTL.sat, h.eval hv, hD, dbs]
    constructor
    · rintro ⟨_, rfl', ev, ⟨ev', h1, h2, h3⟩, rfl, h5⟩
      cases rfl'
      exact ⟨ev', h1, (alloc.vec.Vec.eq_iff _ _).2 (h2.trans (str_val he).symm), h3.trans h5⟩
    · rintro ⟨ev', h1, h2, h3⟩
      exact ⟨_, rfl, ⟨e, ts.map (Term.eval M v), by simpa using hn⟩, ⟨ev', h1, h2 ▸ str_val he, h3⟩, rfl, rfl⟩
  | neg _ ih => intro σ σ' hτ hD v w i hv; simp only [UFormula.sat, MFOTL.sat, ih σ σ' hτ hD v w i hv]
  | and _ _ ih ih' =>
    intro σ σ' hτ hD v w i hv
    simp only [UFormula.sat, MFOTL.sat, ih σ σ' hτ hD v w i (hv.mono Set.subset_union_left),
      ih' σ σ' hτ hD v w i (hv.mono Set.subset_union_right)]
  | @ex x φ φ' _ ih =>
    intro σ σ' hτ hD v w i hv
    simp only [UFormula.sat, MFOTL.sat]
    refine exists_congr fun d => ih σ σ' hτ hD _ _ i fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp [Paper.Val.upd]
    · simpa [Paper.Val.upd, hyx] using hv y ⟨hy, hyx⟩
  | next hI _ ih =>
    intro σ σ' hτ hD v w i hv
    simp only [UFormula.sat, MFOTL.sat, ih σ σ' hτ hD v w _ hv, hτ, hI]
  | prev hI _ ih =>
    intro σ σ' hτ hD v w i hv
    simp only [UFormula.sat, MFOTL.sat, ih σ σ' hτ hD v w _ hv, hτ, hI]
  | since hI _ _ ih ih' =>
    intro σ σ' hτ hD v w i hv
    simp only [UFormula.sat, MFOTL.sat, ih σ σ' hτ hD v w _ (hv.mono Set.subset_union_left),
      ih' σ σ' hτ hD v w _ (hv.mono Set.subset_union_right), hτ, hI]
  | «until» hI _ _ ih ih' =>
    intro σ σ' hτ hD v w i hv
    simp only [UFormula.sat, MFOTL.sat, ih σ σ' hτ hD v w _ (hv.mono Set.subset_union_left),
      ih' σ σ' hτ hD v w _ (hv.mono Set.subset_union_right), hτ, hI]
  | @letin e xs φ φ' ψ ψ' he hn hm h _ ih ih' =>
    intro σ σ' hτ hD v w i hv
    simp only [UFormula.sat, MFOTL.sat]
    let D₂ : ℕ → Set Event := fun j => σ.D j ∪ {ev | ev.1 = str e.1.1 ∧ ∃ v', ev.2.val = xs.map v' ∧ φ.sat M σ v' j}
    refine ih' { σ with D := D₂ } (σ'.extend e xs φ'.fv fun v' j => φ'.sat σ' v' j) hτ ?_ v w i hv
    funext j; ext ev
    simp only [D₂, Paper.Str.extend, hD, dbs, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨ev', h1, h2, h3⟩ | ⟨rfl, u, hu, hxs, hs⟩)
      · exact ⟨ev', .inl h1, h2, h3⟩
      · let u' : String → Value := fun x => (u x).getD (.Bool false)
        have hargs : ev.args = xs.map u' := by
          have := congrArg (List.map fun o : Option Value => o.getD (.Bool false)) hxs
          simpa [u', Function.comp_def] using this.symm
        have hs' := (ih σ σ' hτ hD u' u j fun x hx => by
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hu x (h.fv ▸ hx))
          simp [u', hd]).1 hs
        exact ⟨(str ev.e.1.1, alloc.vec.Vec.from (xs.map u') (by simpa using hm)), .inr ⟨rfl, u', alloc.vec.Vec.from_val _ _, hs'⟩, str_val he,
          (alloc.vec.Vec.from_val _ _).trans hargs.symm⟩
    · rintro ⟨ev', h1 | ⟨h1, u, h2, h3⟩, h4, h5⟩
      · exact .inl ⟨ev', h1, h4, h5⟩
      · refine .inr ⟨Subtype.ext (Prod.ext (utf8_inj ?_) ?_), fun x => some (u x), fun x _ => rfl, ?_, ?_⟩
        · rw [← h4, h1, str_val he]
        · have := ev.arity
          rw [← h5, h2, List.length_map, hn] at this
          exact this.symm
        · rw [← h5, h2]; simp
        · exact (ih σ σ' hτ hD u _ j fun x _ => rfl).2 h3
  | @agg ys op ts ts' gs φ φ' hg ht hs h ih =>
    intro σ σ' hτ hD v w i hv
    classical
    simp only [UFormula.sat, MFOTL.sat]
    set 𝒢 := {v' | φ.sat M σ v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ.fv, v' x = v x} with h𝒢
    set 𝒢' := {v' : Paper.Val (voc M N E) | (∀ x, (v' x).isSome ↔ x ∈ φ'.fv) ∧ gs.map v' = gs.map w ∧ φ'.sat σ' v' i}
      with h𝒢'
    let F : (String → Value) → Paper.Val (voc M N E) := fun u x => if x ∈ φ.fv then some (u x) else none
    have hF : ∀ u, Agree φ.fv u (F u) := fun u x hx => by simp [F, hx]
    have hgw : ∀ x ∈ gs, w x = some (v x) := fun x hx => hv x (.inl hx)
    have him : 𝒢' = F '' 𝒢 := by
      ext u
      constructor
      · rintro ⟨h1, h2, h3⟩
        rw [h.fv] at h1
        let u' : String → Value := fun x => if x ∈ φ.fv then (u x).getD (.Bool false) else v x
        have hu : F u' = u := by
          funext x
          by_cases hx : x ∈ φ.fv
          · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((h1 x).2 hx)
            simp [F, u', hx, hd]
          · have := mt (h1 x).1 hx
            simp only [Option.not_isSome_iff_eq_none] at this
            simp [F, hx, this]
        refine ⟨u', ⟨(ih σ σ' hτ hD u' u i (hu ▸ hF u')).1 h3, fun x hx => ?_, fun x hx => by simp [u', hx]⟩, hu⟩
        have h4 := List.map_inj_left.1 h2 x hx
        rw [hgw x hx] at h4
        simp [u', hg x hx, h4]
      · rintro ⟨u', ⟨h1, h2, h3⟩, rfl⟩
        refine ⟨fun x => ?_, List.map_inj_left.2 fun x hx => ?_, (ih σ σ' hτ hD u' _ i (hF u')).2 h1⟩
        · rw [h.fv]; by_cases hx : x ∈ φ.fv <;> simp [F, hx]
        · rw [hgw x hx]; simp [F, hg x hx, h2 x hx]
    have hinj : Set.InjOn F 𝒢 := by
      rintro u ⟨_, _, hu⟩ u' ⟨_, _, hu'⟩ he
      funext x
      by_cases hx : x ∈ φ.fv
      · simpa [F, hx] using congrFun he x
      · rw [hu x hx, hu' x hx]
    let row (u : String → Value) : Fin ts.length → Value := fun j => (ts[j]).eval M u
    have hrow : ∀ u, List.ofFn (row u) = ts.map (Term.eval M u) := fun u => by
      apply List.ext_getElem <;> simp [row]
    have hev : ∀ u, (Paper.Term.evalList (F u) ts').bind (Paper.toVec ts.length) = some (row u) := fun u => by
      rw [hs.eval (v := u) ((hF u).mono fun x ⟨t, ht', hx⟩ => ht t ht' hx)]
      simp only [Option.bind_some, Paper.toVec, List.length_map, dif_pos]
      congr 1; funext j; simp [row]
    have hy : ((ys.map w).mapM id).bind (Paper.toVec ys.length) = some fun j : Fin ys.length => v ys[j] := by
      have h1 : ys.map w = (ys.map v).map some := by
        rw [List.map_map]; exact List.map_inj_left.2 fun x hx => hv x (.inr hx)
      have h2 : ∀ l : List Value, (l.map some).mapM id = some l := fun l => by
        induction l with
        | nil => rfl
        | cons a l ih => simp [ih]
      rw [h1, h2]
      simp only [Option.bind_some, Paper.toVec, List.length_map, dif_pos]
      congr 1; funext j; simp
    have hyo : List.ofFn (fun j : Fin ys.length => v ys[j]) = ys.map v := by
      apply List.ext_getElem <;> simp
    have hsum : ∀ (fin : 𝒢.Finite) (fin' : 𝒢'.Finite),
        fin'.toFinset.val.map (fun u => (Paper.Term.evalList u ts').bind (Paper.toVec ts.length)) =
          (fin.toFinset.val.map row).map some := fun fin fin' => by
      have : fin'.toFinset = fin.toFinset.image F := by ext u; simp [him]
      rw [this, Finset.image_val_of_injOn (by simpa using hinj), Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun u _ => hev u
    have hrows : ∀ fin : 𝒢.Finite, (fin.toFinset.val.map row).map List.ofFn =
        fin.toFinset.val.map fun u => ts.map (Term.eval M u) := fun fin => by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun u _ => hrow u
    refine and_congr (by rw [him, Set.image_nonempty]) ?_
    constructor
    · rintro ⟨fin', S, hS, y, hy', hy2⟩
      have fin : 𝒢.Finite := Set.Finite.of_finite_image (him ▸ fin') hinj
      refine ⟨fin, ?_⟩
      have hS' : S = fin.toFinset.val.map row := Multiset.map_injective (Option.some_injective _) (hS.trans (hsum fin fin'))
      have hyy := Option.some.inj (hy'.symm.trans hy)
      subst hS' hyy
      have := mem_agg.1 hy2
      rwa [hyo, hrows fin] at this
    · rintro ⟨fin, hm⟩
      have fin' : 𝒢'.Finite := him ▸ fin.image F
      refine ⟨fin', _, (hsum fin fin').symm, _, hy, mem_agg.2 ?_⟩
      rwa [hyo, hrows fin]
  | eq h => intro σ σ' hτ hD v w i hv; simp [UFormula.sat, MFOTL.sat, h.eval hv]
  | note _ ih => intro σ σ' hτ hD v w i hv; simpa only [MFOTL.sat] using ih σ σ' hτ hD v w i hv

/-- **A closed formula means the same in the two logics.** -/
theorem closed_iff {φ : MFOTL} {φ'} (h : Tr M N E φ φ') (hc : φ.fv = ∅) {σ : Trace}
    {σ' : Paper.Str (voc M N E).toSignature} (hτ : σ'.τ = σ.τ) (hD : σ'.D = dbs E σ.D) (v : String → Value)
    (w : Paper.Val (voc M N E)) (i : ℕ) : φ'.sat σ' w i ↔ φ.sat M σ v i :=
  sat_iff h σ σ' hτ hD v w i (by simp [Agree, hc])

end EnfflashVerified.Bridge
#print axioms EnfflashVerified.Bridge.closed_iff
