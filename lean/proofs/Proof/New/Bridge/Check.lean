/-
  The compiler's checks of a policy (`Efc.Pol.ok`, `Efc.Pol.sized`) give the facts the bridge needs (`Tr.of_ok`).
-/
import Proof.New.Bridge.Logic
import Efc.Pol

namespace EnfflashVerified
open Aeneas Aeneas.Std
open Named (utf8)
open Efc.Pol (fvL ok sized small)

mutual
theorem Term.mem_varsL : ∀ (t : Term) (x : String), x ∈ Efc.Pol.Term.varsL t ↔ x ∈ t.vars
  | .var y, x => by simp [Efc.Pol.Term.varsL, Term.vars]
  | .const _, x => by simp [Efc.Pol.Term.varsL, Term.vars]
  | .app _ ts, x => by rw [Efc.Pol.Term.varsL, Term.mem_varsLs ts x, Term.vars]; simp
theorem Term.mem_varsLs : ∀ (ts : List Term) (x : String), x ∈ Efc.Pol.Term.varsLs ts ↔ ∃ t ∈ ts, x ∈ t.vars
  | [], x => by simp [Efc.Pol.Term.varsLs]
  | t :: ts, x => by simp [Efc.Pol.Term.varsLs, Term.mem_varsL t x, Term.mem_varsLs ts x]
end

theorem mem_fvL (φ : MFOTL) (x : String) : x ∈ fvL φ ↔ x ∈ φ.fv := by
  induction φ with
  | pred _ ts => simp [fvL, MFOTL.fv, Term.mem_varsLs]
  | eq t _ => simp [fvL, MFOTL.fv, Term.mem_varsL]
  | _ => simp_all [fvL, MFOTL.fv]

namespace Bridge
variable {M : Meaning} {N : String → ℕ} {E : Finset (String × ℕ)}

mutual
/-- `TrT` without its fact about numbers of arguments. -/
inductive ShT : Term → Paper.Term (voc M N E) → Prop
  | var (x) : ShT (.var x) (.var x)
  | const (c) : ShT (.const c) (.const c.value)
  | app {f : String} {ts ts'} (h : ShTs ts ts') : ShT (.app f ts) (.app f ts')
inductive ShTs : List Term → List (Paper.Term (voc M N E)) → Prop
  | nil : ShTs [] []
  | cons {t t' ts ts'} (h : ShT t t') (hs : ShTs ts ts') : ShTs (t :: ts) (t' :: ts')
end

variable (M N E) in
/-- `Tr` without the facts that `ok` and `sized` check. -/
inductive Sh : MFOTL → UFormula (voc M N E) → Prop
  | top : Sh .top .top
  | pred {e : {e // e ∈ E}} {ts ts'} (hn : ts.length = e.1.2) (h : ShTs ts ts') : Sh (.pred e.1.1 ts) (.pred e ts')
  | neg {φ φ'} (h : Sh φ φ') : Sh (.neg φ) (.neg φ')
  | and {φ φ' ψ ψ'} (h : Sh φ φ') (h' : Sh ψ ψ') : Sh (.and φ ψ) (.and φ' ψ')
  | ex {x φ φ'} (h : Sh φ φ') : Sh (.ex x φ) (.ex x φ')
  | next {I I' φ φ'} (hI : ∀ n, n ∈ I ↔ n ∈ I') (h : Sh φ φ') : Sh (.next I φ) (.next I' φ')
  | prev {I I' φ φ'} (hI : ∀ n, n ∈ I ↔ n ∈ I') (h : Sh φ φ') : Sh (.prev I φ) (.prev I' φ')
  | since {I I' φ φ' ψ ψ'} (hI : ∀ n, n ∈ I ↔ n ∈ I') (h : Sh φ φ') (h' : Sh ψ ψ') :
      Sh (.since I φ ψ) (.since I' φ' ψ')
  | «until» {I I' φ φ' ψ ψ'} (hI : ∀ n, n ∈ I ↔ n ∈ I') (h : Sh φ φ') (h' : Sh ψ ψ') :
      Sh (.until I φ ψ) (.until I' φ' ψ')
  | letin {e : {e // e ∈ E}} {xs φ φ' ψ ψ'} (hn : xs.length = e.1.2) (h : Sh φ φ') (h' : Sh ψ ψ') :
      Sh (.letin e.1.1 xs φ ψ) (.letin e xs φ' ψ')
  | agg {ys} {op : Efc.Core.Operator} {ts ts' gs φ φ'} (hs : ShTs ts ts') (h : Sh φ φ') :
      Sh (.agg ys (opName op) ts gs φ) (.agg ys (op, ts.length, ys.length) ts' gs φ')
  | eq {t t' c} (h : ShT t t') : Sh (.eq t c) (.eq t' c.value)
  | note {s φ φ'} (h : Sh φ φ') : Sh (.note s φ) φ'

variable {ar : String → Option ℕ} (har : ∀ s n, ar s = some n → N s = n)
include har

mutual
theorem ShT.tr : ∀ {t : Term} {t' : Paper.Term (voc M N E)}, ShT t t' → Efc.Pol.Term.arOk ar t = true → TrT M N E t t'
  | _, _, .var x, _ => .var x
  | _, _, .const c, _ => .const c
  | _, _, .app h, ho => by
    simp only [Efc.Pol.Term.arOk, Bool.and_eq_true, beq_iff_eq] at ho
    exact .app (har _ _ ho.1).symm (h.tr ho.2)
theorem ShTs.tr : ∀ {ts : List Term} {ts' : List (Paper.Term (voc M N E))}, ShTs ts ts' → Efc.Pol.Term.arOks ar ts = true →
    TrTs M N E ts ts'
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, ho => by
    simp only [Efc.Pol.Term.arOks, Bool.and_eq_true] at ho
    exact .cons (h.tr ho.1) (hs.tr ho.2)
end

omit har in
theorem fits {s : String} (h : small s = true) : Fits s := by
  have h1 : s.utf8ByteSize < 4294967296 := of_decide_eq_true h
  have h2 : (utf8 s).length = s.utf8ByteSize := by simp [utf8, Named.bytes]
  have : (4294967295 : ℕ) ≤ Usize.max := by scalar_tac
  unfold Fits; omega

/-- **The checks give the facts that the bridge needs.** -/
theorem Tr.of_ok {φ : MFOTL} {φ'} (h : Sh M N E φ φ') (ho : ok ar φ = true) (hz : sized φ = true) : Tr M N E φ φ' := by
  induction h with
  | top => exact .top
  | pred hn h => simp only [sized, Bool.and_eq_true] at hz; exact .pred (fits hz.1) hn (h.tr har ho)
  | neg _ ih => exact .neg (ih ho hz)
  | and _ _ ih ih' =>
    simp only [ok, sized, Bool.and_eq_true] at ho hz; exact .and (ih ho.1 hz.1) (ih' ho.2 hz.2)
  | ex _ ih => exact .ex (ih ho hz)
  | next hI _ ih => exact .next hI (ih ho hz)
  | prev hI _ ih => exact .prev hI (ih ho hz)
  | since hI _ _ ih ih' =>
    simp only [ok, sized, Bool.and_eq_true] at ho hz; exact .since hI (ih ho.1 hz.1) (ih' ho.2 hz.2)
  | «until» hI _ _ ih ih' =>
    simp only [ok, sized, Bool.and_eq_true] at ho hz; exact .until hI (ih ho.1 hz.1) (ih' ho.2 hz.2)
  | letin hn _ _ ih ih' =>
    simp only [ok, sized, Bool.and_eq_true, decide_eq_true_eq] at ho hz
    refine .letin (fits hz.1.1) hn ?_ (ih ho.1.2 hz.1.2) (ih' ho.2 hz.2)
    have : (4294967295 : ℕ) ≤ Usize.max := by scalar_tac
    omega
  | agg hs _ ih =>
    simp only [ok, sized, Bool.and_eq_true, List.all_eq_true, List.mem_append, List.contains_iff_mem, mem_fvL,
      Term.mem_varsLs] at ho hz
    exact .agg (fun x hx => ho.1.1 x (.inl hx)) (fun t ht x hx => ho.1.1 x (.inr ⟨t, ht, hx⟩)) (hs.tr har ho.1.2) (ih ho.2 hz.2)
  | eq h => exact .eq (h.tr har ho)
  | note _ ih => exact .note (ih ho hz)

/-- **The bridge, for policies that pass the check.** -/
theorem ok_iff {φ : MFOTL} {φ'} (h : Sh M N E φ φ') (ho : ok ar φ = true)
    (hz : sized φ = true) (hc : φ.fv = ∅) {σ : Trace}
    {σ' : Paper.Str (voc M N E).toSignature} (hτ : σ'.τ = σ.τ) (hD : σ'.D = dbs E σ.D) (v : String → Value)
    (w : Paper.Val (voc M N E)) (i : ℕ) : φ'.sat σ' w i ↔ φ.sat M σ v i :=
  closed_iff (Tr.of_ok har h ho hz) hc hτ hD v w i

omit har in
/-- Without the facts the two logics differ: `[y] ← op(; x; ⊤)` groups by `x`, which is not free in `⊤`. Today it is false for
    all `y`; in the new logic it is true for the `y` that `op` gives. -/
theorem group_differs (op : Efc.Core.Operator) (d : Value) (hM : [d] ∈ M.agg (str (opName op)) 1 {[]}) (σ : Trace)
    (σ' : Paper.Str (voc M N E).toSignature) (i : ℕ) :
    let φ : MFOTL := .agg ["y"] (opName op) [] ["x"] .top
    let φ' : UFormula (voc M N E) := .agg ["y"] (op, 0, 1) [] ["x"] .top
    Sh M N E φ φ' ∧ φ.sat M σ (fun _ => d) i ∧ ¬ φ'.sat σ' (fun _ => some d) i := by
  refine ⟨.agg (ts := []) .nil .top, ?_, ?_⟩
  · simp only [MFOTL.sat]
    have he : {v' : String → Value | True ∧ (∀ x ∈ ["x"], v' x = d) ∧ ∀ x ∉ MFOTL.top.fv, v' x = d} = {fun _ => d} := by
      ext u; simp only [MFOTL.fv, Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => funext fun x => h.2.2 x (by simp), fun h => by simp [h]⟩
    refine ⟨⟨fun _ => d, by simp⟩, he ▸ Set.finite_singleton _, ?_⟩
    have : ∀ fin : {v' : String → Value | True ∧ (∀ x ∈ ["x"], v' x = d) ∧ ∀ x ∉ MFOTL.top.fv, v' x = d}.Finite,
        fin.toFinset = {fun _ => d} := fun fin => by ext u; rw [Set.Finite.mem_toFinset, he]; simp
    rw [this]; simpa using hM
  · simp only [UFormula.sat]
    rintro ⟨⟨u, h1, h2, -⟩, -⟩
    have h3 : u "x" = some d := by simpa using h2
    have := (h1 "x").1 (by simp [h3])
    simp [UFormula.fv] at this

end Bridge
end EnfflashVerified
#print axioms EnfflashVerified.Bridge.ok_iff
#print axioms EnfflashVerified.Bridge.group_differs
