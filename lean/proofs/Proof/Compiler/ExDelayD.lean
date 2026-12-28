/-
  `exDelay`, part D: the excuse of `◇_I ψ` deferred to `τⱼ + b` is sound. If the held let that
  `heldOk` accepts had a row added at a time-point `j'` (in its window of the deadline, after
  `j` if marked) with the excuse's arguments, then `ψ` held at `j'`, so `◇_I ψ` at `j`
  (`held_ev_core`).
-/
import Proof.Compiler.HeldSem
import Proof.Compiler.Replay1
import Proof.Compiler.ExDelayC
import Proof.EvTime

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

theorem held_ev_core (hN : DomOk N) (hid : IdentVar N) {ctx : Enf.Ctx} {m : Enf.LetMap} {cb : Efc.Span}
    {i0 i : Efc.Interval} (hi : i = Enf.setB cb i0) {I : Draft.Interval} (hI : interval i0 = some I)
    {b : ℕ} (hdl : delayOf i = some (b : Int)) {g : Enf.TF} {h : Enf.Held}
    (hokh : Enf.heldOk ctx m ctx.held i g (some h) = true) (hgok : Ok (S := S) N g)
    {φg ψ : UFormula S.voc} (hg : formula N g = some φg) (hψ : ∀ σ v j, φg.sat σ v j ↔ ψ.sat σ v j)
    {σA SX : Draft.Str S.voc} (hm : Monotone SX.τ) (hSX : ∀ v k, ψ.sat σA v k → ψ.sat SX v k)
    {j t : ℕ} (ht : t = SX.τ j + b) {u : (S.voc.𝕍 → S.voc.𝔻)} {ds : List S.voc.𝔻}
    (hu : (terms N h.args).map (Term.eval S.voc u) = ds)
    (htab : ∀ ld ∈ ctx.held, ld.name = h.name → ∀ (lo hi : Efc.Span) (tr : Enf.Trigger),
      ld.switchPos = some (.once (.B lo hi) tr) →
      ∃ j', SX.τ j' ≤ t ∧ (t - SX.τ j' : ℤ) ≤ hi.minSeconds - lo.minSeconds ∧ (h.marker = true → SX.τ j' = SX.τ j → j ≤ j') ∧
        ∃ w, TS (S := S) N tr σA w j' ∧
          (terms N ((ld.args.map (·.1)).map Enf.dummyVar)).map (Term.eval S.voc w) = ds) :
    (Draft.Formula.«until» I .top ψ).sat SX u j := by
  obtain ⟨ld, hld, hn, a, bb, tr, hiab, hab, hsw, hmk, hsem⟩ := heldOk_sound hN hid hokh hgok
  obtain ⟨j', hle, hlo, hjj, w, hw, hwe⟩ := htab ld hld hn _ _ tr hsw
  have hT := hsem σA u w j' ds hu hwe hw
  obtain ⟨φ', hφ', hs⟩ := hT
  rw [hg] at hφ'; cases hφ'
  have hψA := (hψ σA u j').1 hs
  rw [hiab] at hdl
  simp only [delayOf, Option.some.injEq] at hdl
  -- the interval of the effect, `[a, bb]`, with `bb = b`
  have hs' : Enf.setB cb i0 = .B a bb := hi ▸ hiab
  have hmem := setB_mem hI hs'
  obtain ⟨an, han⟩ := setB_left hI hs'
  have hab' : an ≤ b := by omega
  refine until_of_held hm hab' (fun d h1 h2 => hmem d (by omega) (by omega)) ht hle ?_ ?_ (hSX u j' hψA)
  · have e : (Efc.Span.second (bb.minSeconds - a.minSeconds)).minSeconds - (Efc.Span.second 0).minSeconds =
        bb.minSeconds - a.minSeconds := by simp [Efc.Span.minSeconds]
    rw [e] at hlo
    omega
  · intro h0
    by_contra hlt
    have h1 := hm (show j' ≤ j by omega)
    have e : (Efc.Span.second (bb.minSeconds - a.minSeconds)).minSeconds - (Efc.Span.second 0).minSeconds =
        bb.minSeconds - a.minSeconds := by simp [Efc.Span.minSeconds]
    rw [e] at hlo
    exact hlt (hjj (by rw [hmk, han, h0]; rfl) (by omega))

end EnfflashVerified
