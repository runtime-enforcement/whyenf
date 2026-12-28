/-
  A policy (`MFOTL`) and the formula with events of a finite set `E` that it is translated into (`Tr`): they mean the same
  (`sat_iff`), if the names of events fit in memory, which the compiler checks (`Efc.Pol.sized`).
-/
import trusted.Spec.Tool
import Spec.Tool
import Proof.New.Value
import Proof.New.Mean
import Efc.Pol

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
  agg op _ m S := M.agg (str (opName op)) m S

variable (M : Meaning) (N : String → ℕ) (E : Finset (String × ℕ))

/-- The vocabulary with the events `E`, on the tool's values and with the meaning `M`. -/
noncomputable abbrev voc : Draft.Vocabulary := Gen.voc (gen M N) E

/-! ## The translation -/

mutual
/-- `t` is written as `t'`: constants as their values. -/
inductive TrT : Term → Draft.Term (voc M N E).toNames → Prop
  | var (x : String) : TrT (.var x) (.var x)
  | const (c : Const) : TrT (.const c) (.const c.value)
  | app {f : String} {ts ts'} (h : TrTs ts ts') : TrT (.app f ts) (.app f ts')
inductive TrTs : List Term → List (Draft.Term (voc M N E).toNames) → Prop
  | nil : TrTs [] []
  | cons {t t' ts ts'} (h : TrT t t') (hs : TrTs ts ts') : TrTs (t :: ts) (t' :: ts')
end

/-- The name `s` fits in memory. -/
def Fits (s : String) : Prop := (utf8 s).length ≤ Usize.max

theorem str_val {s : String} (h : Fits s) : (str s).val = utf8 s := by
  unfold str; exact (congrArg _ (dif_pos h)).trans (alloc.vec.Vec.from_val _ _)

theorem fits {s : String} (h : Efc.Pol.small s = true) : Fits s := by
  have h1 : s.utf8ByteSize < 4294967296 := of_decide_eq_true h
  have h2 : (utf8 s).length = s.utf8ByteSize := by simp [utf8, Named.bytes]
  have : (4294967295 : ℕ) ≤ Usize.max := by scalar_tac
  unfold Fits; omega

theorem fits_builtin {n : String} (h : n = "tp" ∨ n = "ts" ∨ n = "tick") : Fits n := by
  rcases h with rfl | rfl | rfl <;> exact fits (by decide +kernel)

/-- `φ` is written as `φ'`. -/
inductive Tr : MFOTL → UFormula (voc M N E) → Prop
  | top : Tr .top .top
  | pred {e : {e // e ∈ E}} {ts ts'} (hn : ts.length = e.1.2) (h : TrTs M N E ts ts') : Tr (.pred e.1.1 ts) (.pred e ts')
  | neg {φ φ'} (h : Tr φ φ') : Tr (.neg φ) (.neg φ')
  | and {φ φ' ψ ψ'} (h : Tr φ φ') (h' : Tr ψ ψ') : Tr (.and φ ψ) (.and φ' ψ')
  | ex {x : String} {φ φ'} (h : Tr φ φ') : Tr (.ex x φ) (.ex x φ')
  | next {I φ φ'} (h : Tr φ φ') : Tr (.next I φ) (.next I φ')
  | prev {I φ φ'} (h : Tr φ φ') : Tr (.prev I φ) (.prev I φ')
  | since {I φ φ' ψ ψ'} (h : Tr φ φ') (h' : Tr ψ ψ') : Tr (.since I φ ψ) (.since I φ' ψ')
  | «until» {I φ φ' ψ ψ'} (h : Tr φ φ') (h' : Tr ψ ψ') : Tr (.«until» I φ ψ) (.«until» I φ' ψ')
  | letin {e : {e // e ∈ E}} {xs : List String} {φ φ' ψ ψ'} (hn : xs.length = e.1.2) (h : Tr φ φ') (h' : Tr ψ ψ') :
      Tr (.letin e.1.1 xs φ ψ) (.letin e xs φ' ψ')
  | agg {ys gs : List String} {op : Efc.Core.Operator} {ts ts' φ φ'} (hs : TrTs M N E ts ts') (h : Tr φ φ') :
      Tr (.agg ys (opName op) ts gs φ) (.agg ys (op, ts.length, ys.length) ts' gs φ')
  | eq {t t'} {c : Const} (h : TrT M N E t t') : Tr (.eq t c) (.eq t' c.value)
  | note {s φ φ'} (h : Tr φ φ') : Tr (.note s φ) φ'

variable {M N E}

/-! ## Terms -/

mutual
theorem TrT.vars : ∀ {t : Term} {t'}, TrT M N E t t' → t'.vars (voc M N E) = t.frees
  | _, _, .var x => (vars_var (V := voc M N E)).trans frees_var.symm
  | _, _, .const c => (vars_const (V := voc M N E)).trans frees_const.symm
  | _, _, .app h => (vars_app (V := voc M N E)).trans (h.vars.trans frees_app.symm)
theorem TrTs.vars : ∀ {ts : List Term} {ts'}, TrTs M N E ts ts' →
    {x | ∃ t ∈ ts', x ∈ t.vars (voc M N E)} = {x | ∃ t ∈ ts, x ∈ t.frees}
  | _, _, .nil => by simp
  | _, _, .cons h hs => by
    have h1 := h.vars; have h2 := hs.vars
    ext x; have h3 := Set.ext_iff.1 h2 x
    simp only [Set.mem_setOf_eq] at h3
    simp only [Set.mem_setOf_eq, List.exists_mem_cons_iff, h1, h3]
end

mutual
theorem TrT.eval {v : String → Value} : ∀ {t : Term} {t'}, TrT M N E t t' → t'.eval (voc M N E) v = t.value M v
  | _, _, .var x => (eval_var (V := voc M N E)).trans value_var.symm
  | _, _, .const c => (eval_const (V := voc M N E)).trans value_const.symm
  | _, _, .app h => (eval_app (V := voc M N E)).trans ((congrArg _ h.eval).trans value_app.symm)
theorem TrTs.eval {v : String → Value} : ∀ {ts : List Term} {ts'}, TrTs M N E ts ts' →
    ts'.map (Draft.Term.eval (voc M N E) v) = ts.map (Draft.Term.value M v)
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [List.map_cons, List.map_cons, h.eval, hs.eval]
end

theorem TrTs.sub {ts : List Term} {ts'} (h : TrTs M N E ts ts') (A : Set String) :
    (∀ t ∈ ts', t.vars (voc M N E) ⊆ A) ↔ ∀ t ∈ ts, t.frees ⊆ A := by
  have h1 : ∀ {ι : Type} (l : List ι) (f : ι → Set String), (∀ t ∈ l, f t ⊆ A) ↔ {x | ∃ t ∈ l, x ∈ f t} ⊆ A :=
    fun l f => ⟨fun h x ⟨t, ht, hx⟩ => h t ht hx, fun h t ht x hx => h ⟨t, ht, hx⟩⟩
  rw [h1, h1, h.vars]

/-! ## Formulas -/

theorem Tr.fv {φ : MFOTL} {φ'} (h : Tr M N E φ φ') : φ'.fv = φ.frees := by
  induction h with
  | top => rfl
  | pred _ h => exact h.vars
  | neg _ ih | next _ ih | prev _ ih | note _ ih => exact ih
  | letin _ _ _ _ ih => exact ih
  | and _ _ ih ih' | since _ _ ih ih' | «until» _ _ ih ih' => exact congrArg₂ (· ∪ ·) ih ih'
  | ex _ ih => exact congrArg (· \ _) ih
  | agg => rfl
  | eq h => exact h.vars

/-- `σ'` has the events of `σ` that are in `E`, with their numbers of arguments. -/
def Shows (E : Finset (String × ℕ)) (σ' : Draft.Str (voc M N E)) (σ : Read) : Prop :=
  σ'.τ = σ.τ ∧ ∀ j (e : {e // e ∈ E}) (args : List Value), Fits e.1.1 →
    ((e, args) ∈ σ'.D j ↔ (e.1.1, args) ∈ σ.D j ∧ args.length = e.1.2)

/-- **The two formulas mean the same.** -/
theorem sat_iff {φ : MFOTL} {φ'} (h : Tr M N E φ φ') (hz : Efc.Pol.sized φ = true) :
    ∀ {σ : Read} {σ' : Draft.Str (voc M N E)}, Shows E σ' σ → ∀ (v : String → Value) (i : ℕ), φ'.sat σ' v i ↔ φ.On M σ v i := by
  induction h with
  | top => intros; exact Iff.rfl
  | @pred e ts ts' hn h =>
    intro σ σ' hσ v i
    simp only [Efc.Pol.sized, Bool.and_eq_true] at hz
    refine ((hσ.2 i e _ (fits hz.1)).trans ?_).trans on_pred.symm
    rw [h.eval]
    exact and_iff_left ((List.length_map _).trans hn)
  | neg _ ih => intro σ σ' hσ v i; exact not_congr (ih hz hσ v i)
  | and _ _ ih ih' =>
    intro σ σ' hσ v i
    simp only [Efc.Pol.sized, Bool.and_eq_true] at hz
    exact and_congr (ih hz.1 hσ v i) (ih' hz.2 hσ v i)
  | ex _ ih => intro σ σ' hσ v i; exact exists_congr fun d => ih hz hσ _ i
  | next _ ih => intro σ σ' hσ v i; simp only [Draft.Formula.sat, on_next, ih hz hσ, hσ.1]
  | prev _ ih => intro σ σ' hσ v i; simp only [Draft.Formula.sat, on_prev, ih hz hσ, hσ.1]
  | since _ _ ih ih' =>
    intro σ σ' hσ v i
    simp only [Efc.Pol.sized, Bool.and_eq_true] at hz
    simp only [Draft.Formula.sat, on_since, ih hz.1 hσ, ih' hz.2 hσ, hσ.1]
  | «until» _ _ ih ih' =>
    intro σ σ' hσ v i
    simp only [Efc.Pol.sized, Bool.and_eq_true] at hz
    simp only [Draft.Formula.sat, on_until, ih hz.1 hσ, ih' hz.2 hσ, hσ.1]
  | @letin e xs φ φ' ψ ψ' hn _ _ ih ih' =>
    intro σ σ' hσ v i
    simp only [Efc.Pol.sized, Bool.and_eq_true] at hz
    refine Iff.trans ?_ on_letin.symm
    refine @ih' hz.2 ⟨σ.τ, fun j => σ.D j ∪ {ev | ∃ v', ev = (e.1.1, xs.map v') ∧ φ.On M σ v' j}, σ.mono⟩
      ⟨σ'.τ, fun j => σ'.D j ∪ {ev | ∃ v', ev = (e, xs.map v') ∧ φ'.sat σ' v' j}⟩ ⟨hσ.1, fun j e' args he' => ?_⟩ v i
    refine (or_congr (hσ.2 j e' args he') Iff.rfl).trans ?_
    constructor
    · rintro (⟨h1, h2⟩ | ⟨v', h1, h2⟩)
      · exact ⟨.inl h1, h2⟩
      · cases h1
        exact ⟨.inr ⟨v', rfl, (ih hz.1.2 hσ v' j).1 h2⟩, (List.length_map _).trans hn⟩
    · rintro ⟨h1 | ⟨v', h1, h2⟩, h3⟩
      · exact .inl ⟨h1, h3⟩
      · obtain ⟨h4, rfl⟩ := Prod.mk.inj h1
        refine .inr ⟨v', Prod.ext (Subtype.ext (Prod.ext h4 ?_)) rfl, (ih hz.1.2 hσ v' j).2 h2⟩
        rw [← h3, ← hn]; exact List.length_map _
  | @agg ys gs op ts ts' φ φ' hs h ih =>
    intro σ σ' hσ v i
    simp only [Efc.Pol.sized, Bool.and_eq_true] at hz
    rw [on_agg]
    have hG : {v' : String → Value | φ'.sat σ' v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ'.fv, v' x = v x} = Group M φ gs σ v i := by
      ext v'; exact and_congr (ih hz.2 hσ v' i) (and_congr Iff.rfl (by rw [h.fv]))
    have key : ∀ G G' : Set (String → Value), G = G' →
        ((G.Nonempty ∧ ∃ fin : G.Finite, ys.map v ∈ (voc M N E).ωhat (op, ts.length, ys.length) ys.length
            (fin.toFinset.val.map fun v' => ts'.map (Draft.Term.eval (voc M N E) v'))) ↔
          G'.Nonempty ∧ ∃ fin : G'.Finite, ys.map v ∈ M.agg (str (opName op)) ys.length
            (fin.toFinset.val.map fun v' => ts.map (Draft.Term.value M v'))) := by
      rintro G _ rfl
      refine and_congr Iff.rfl (exists_congr fun fin => ?_)
      simp only [hs.eval]
      exact Finset.mem_filter.trans (and_iff_left (List.length_map _))
    refine and_congr (by rw [h.fv]) (and_congr ?_ (key _ _ hG))
    rw [h.fv]; exact hs.sub _
  | eq h => intro σ σ' hσ v i; exact iff_of_eq (congrArg (· = _) h.eval)
  | note _ ih => intro σ σ' hσ v i; exact ih hz hσ v i

/-! ## Names -/

theorem utf8_inj {s s' : String} (h : utf8 s = utf8 s') : s = s' := by
  have h1 : s.toByteArray.data.toList = s'.toByteArray.data.toList := by
    refine List.map_injective_iff.2 (fun a b hab => ?_) h
    have := congrArg UScalar.val hab
    simpa [u8, UScalar.ofNatCore, UScalar.val, UInt8.toNat_inj] using this
  exact String.toByteArray_inj.1 <| ByteArray.ext (Array.ext' h1)

/-- The events of the trace `D` that are in `E`, with their numbers of arguments. -/
def dbs (E : Finset (String × ℕ)) (D : ℕ → Set Event) (i : ℕ) : Draft.DB (voc M N E).toSignature :=
  {ev | ∃ ev' ∈ D i, ev'.1.val = utf8 ev.e.1.1 ∧ ev'.2.val = ev.args}

theorem shows_dbs {σ : Trace} {σ' : Draft.Str (voc M N E)} (hτ : σ'.τ = σ.τ)
    (hD : ∀ j, σ'.D j = {x | ∃ ev ∈ dbs (M := M) (N := N) E σ.D j, x = (ev.e, ev.args)}) : Shows E σ' σ.toRead := by
  refine ⟨hτ, fun j e args he => ?_⟩
  rw [hD]
  constructor
  · rintro ⟨ev, ⟨ev', h1, h2, h3⟩, h4⟩
    cases h4
    exact ⟨⟨ev', h1, (alloc.vec.Vec.eq_iff _ _).2 (h2.trans (str_val he).symm), h3⟩, ev.arity⟩
  · rintro ⟨⟨ev', h1, h2, h3⟩, h4⟩
    exact ⟨⟨e, args, h4⟩, ⟨ev', h1, h2 ▸ str_val he, h3⟩, rfl⟩

end EnfflashVerified.Bridge
#print axioms EnfflashVerified.Bridge.sat_iff
#print axioms EnfflashVerified.Bridge.shows_dbs
