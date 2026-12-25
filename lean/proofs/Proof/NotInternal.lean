/-
  **No event or let of the policy is an obligation's** (`Internal`), so hiding the obligations
  (`hideTrace`) does not change whether the policy holds.

  * `notInternal`: from the checks of `Fragment.checks`, for the lets and for the events of the
    signature; `hknown` says that the formula has no other names. No check of `Fragment.checks`
    says that.
  * `notInternal_of_plain`: from the single check `noOblNames`, which is not in `Fragment.checks`.
-/
import Proof.NamesOf
import Proof.Hide
import Proof.FormNames

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std EnfflashCore

variable {sg : Sig} {f0 : TyFormula} {o : Fragment.Out} {I : Interp} {N : Names String V}

/-- An event of the signature has no obligation's name. -/
theorem sig_notInternal (hint : Arity.internalOk sg f0 o.sf o.l o.pg o.tnf' o.lf = true)
    (hkept : Arity.namesKept sg f0 = true) {n : String} (hn : n ∈ fNames f0) (he : Arity.isEvent sg n = true) :
    Arity.isInternal (EF.san n) = false := by
  have hs : EF.san n = n := by
    have := List.all_eq_true.1 hkept n hn
    simpa [he] using this
  rw [hs]
  unfold Arity.internalOk Arity.internalOkD at hint
  rw [Bool.and_eq_true] at hint
  have he' := he
  unfold Arity.isEvent at he'
  split at he'
  · rename_i p hp
    unfold Sig.find? at hp
    obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 hp
    have hxn : x.1 = n := by simpa using List.find?_some hx
    have := List.all_eq_true.1 hint.2 x (List.mem_of_find?_eq_some hx)
    obtain ⟨x1, x2⟩ := x
    simp only at hxn; subst hxn
    simpa [he] using this
  · cases he'

/-- A let's name in the table of names is no obligation's. -/
theorem let_notInternal (hint : Arity.internalOk sg f0 o.sf o.l o.pg o.tnf' o.lf = true)
    (huses : Arity.usesOk sg f0 o.sf o.l = true) (hA : Arity.namesApart o.sf = true) {n : String}
    (hl : (∃ d ∈ o.lf.lets, d.name = n) ∨ ∃ q ∈ frontLets false f0, q.1 = n) {p : ℕ}
    (hp : o.l.names[p]? = some (EF.san n)) : Arity.isInternal (EF.san n) = false := by
  have hk : Arity.evNum sg f0 o.sf o.pg o.tnf' n = p := by
    have hp' := hp
    rw [(usesParts huses).names, Array.getElem?_toList] at hp'
    unfold Arity.evNum Arity.evNumD Arity.numOfF
    rw [find_of_names hA hp']
  unfold Arity.internalOk Arity.internalOkD at hint
  rw [Bool.and_eq_true, List.all_eq_true] at hint
  have h := hint.1 (Arity.evNum sg f0 o.sf o.pg o.tnf' n) (by
    rcases hl with ⟨d, hd, rfl⟩ | ⟨q, hq, rfl⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))
  rw [hk, hp] at h
  simpa using h

/-- **No name of the policy is an obligation's.** -/
theorem notInternal (hN : NamesOk sg f0 o I N)
    (hint : Arity.internalOk sg f0 o.sf o.l o.pg o.tnf' o.lf = true) (hkept : Arity.namesKept sg f0 = true)
    (huses : Arity.usesOk sg f0 o.sf o.l = true) (hA : Arity.namesApart o.sf = true)
    (hknown : ∀ n ∈ fNames f0, Arity.isEvent sg n = true ∨ (∃ d ∈ o.lf.lets, d.name = n) ∨
      ∃ q ∈ frontLets false f0, q.1 = n)
    {n : String} (hn : n ∈ fNames f0) : ¬ Internal o (N.ev n) := by
  rintro ⟨m, hm, hi⟩
  obtain rfl := hN.evName n hn m hm
  have := (hknown n hn).elim (sig_notInternal hint hkept hn) fun hl => let_notInternal hint huses hA hl hm
  rw [this] at hi; cases hi

/-- The check that would discharge `hknown`: no name of the formula is written like an obligation's. -/
def noOblNames (f0 : TyFormula) : Bool := (fNames f0).all fun n => !Arity.isInternal (EF.san n)

theorem notInternal_of_plain (hN : NamesOk sg f0 o I N) (h : noOblNames f0 = true) {n : String}
    (hn : n ∈ fNames f0) : ¬ Internal o (N.ev n) := by
  rintro ⟨m, hm, hi⟩
  obtain rfl := hN.evName n hn m hm
  have := List.all_eq_true.1 h n hn
  rw [hi] at this; cases this

/-- **`hφ` of `hide_sat`** for `H = {p | Internal o p}`, for the policy `f` before typing. -/
theorem names_notInternal {S : Sem V} {f : Efc.F String Unit} {φ : UFormula S.voc} (hφ : formula N f = some φ)
    (hf : ∀ n ∈ fNames f, n ∈ fNames f0) (h : ∀ n ∈ fNames f0, ¬ Internal o (N.ev n)) :
    ∀ e ∈ φ.names, e ∉ {p | Internal o p} := by
  intro e he
  obtain ⟨n, hn, rfl⟩ := formula_names' N f hφ e he
  exact h n (hf n hn)

end EnfflashVerified
