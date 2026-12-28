/-
  **The renaming of the lets with a negative switch is sound on the logic's structure**
  (`negP_fut`): there a let `x` that reads the future has the rows of its body's models, which
  are among the rows of its `_neg` version (whose switch over-approximates the body), and its
  `_pos` version has no rows (`deadLet`).
-/
import Proof.Future.Sem
import Proof.Compiler.NegHyp
import Proof.Future.Names

namespace EnfflashVerified.Future
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc EnfflashVerified.Logic

variable {V : Type} {S : EnfflashCore.Sem V}

theorem negP_fut {N : Names Efc.TVar V} {G : List String} {σ : Draft.Str S.voc}
    {Γ : Set (Obl S.voc)} {Fs : List (FLet S.voc)}
    (hnd : ∀ f ∈ Fs, ∀ g ∈ Fs, f.e = g.e → f = g) (hob : ∀ f ∈ Fs, ∀ o ∈ Γ, f.e ≠ o.2.1)
    (hnames : ∀ f ∈ Fs, ∀ e ∈ f.body.names, e ∉ futNames Γ Fs)
    (hx : ∀ x ∈ G, ∃ f ∈ Fs, f.e = N.ev x ∧
      LetMeansFor (withObl (withFut σ (withObl σ Γ) Fs) Γ) .plus (N.ev (x ++ "_neg")) f.xs f.body)
    (hd : ∀ x ∈ G, ∃ f ∈ Fs, f.e = N.ev (x ++ "_pos") ∧ f.body = .neg .top) :
    NegP (S := S) N G (withObl (withFut σ (withObl σ Γ) Fs) Γ) := by
  intro x hxG ts w i
  constructor
  · intro hev
    simp only [Draft.Formula.sat] at hev ⊢
    obtain ⟨f, hf, hfe, hp⟩ := hx x hxG
    rw [← hfe] at hev
    exact hp i _ ((withFut_means hnd hob hnames hf i _).1 hev)
  · intro hev
    simp only [Draft.Formula.sat] at hev
    obtain ⟨f, hf, hfe, hb⟩ := hd x hxG
    rw [← hfe] at hev
    obtain ⟨v, -, hs⟩ := (withFut_means hnd hob hnames hf i _).1 hev
    rw [hb] at hs
    exact absurd trivial hs

/-- A numbered name not prefixed as an obligation is no obligation's event. -/
theorem ev_not_obl {M : EFNames V} {N : Names String V} (hC : Compat M (Front.liftN N)) {n : String}
    {xs : List String} (hinjn : ∀ a, a ≠ EF.san n → M.rel a ≠ M.rel (EF.san n))
    (hpc : EF.isPrefix (EF.san n) "Cau_" = false) (hps : EF.isPrefix (EF.san n) "Sup_" = false)
    {o : Obl S.voc} (ho : o ∈ letObls (S := S) N xs) : N.ev n ≠ o.2.1 := by
  obtain ⟨y, hy, b, rfl⟩ := mem_letObls' ho
  intro h
  cases b
  · simp only [Bool.false_eq_true, if_false] at h
    by_cases hs : EF.san ("Sup_" ++ y) = EF.san n
    · rw [← hs, san_sup, isPrefix_append] at hps; cases hps
    · exact hinjn _ hs (by rw [hC.rel, hC.rel]; exact h.symm)
  · simp only [if_true] at h
    by_cases hs : EF.san ("Cau_" ++ y) = EF.san n
    · rw [← hs, san_cau, isPrefix_append] at hpc; cases hpc
    · exact hinjn _ hs (by rw [hC.rel, hC.rel]; exact h.symm)

end EnfflashVerified.Future
