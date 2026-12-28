/-
  **The two theorems of the statement**: `enforces : Enforces` and `keepsRunning : KeepsRunning`. The runs of the statement
  are those of the loop (`Run.lean`, `Cut.lean`), and the policy is the compiler's formula (`Bridge`).
-/
import Proof.New.Points
import Proof.New.Cut
import Proof.New.Bridge.Arity

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result enfflash_core EnfflashCore
open Named (utf8 Same bytes IsEvent)
open value (Value)
open Bridge (Accepted IsEv undb FitsEv ofTrace arityOf pro)
open Classical

/-! ## The functions -/

theorem meaning_eq (M : EnfflashVerified.Meaning) (ar : String → ℕ) : meaning ar M.fn M.agg = Bridge.gen M ar := by
  have e : ∀ op : Efc.Core.Operator, opName op = Bridge.opName op := by rintro (a | s) <;> [cases a; skip] <;> rfl
  unfold meaning Bridge.gen
  simp only [str_eq, e]

/-! ## The program -/

/-- What the compiler writes, the tool reads. -/
theorem reads_of {py : Option String} {fs : Bool} {s : Efc.Sig} {f : Efc.F String Unit} {c : Efc.Core.Compiled} (h : Efc.Compiles py fs s f c)
    {P : EnfflashVerified.Program} (h1 : P.1.val = bytes c.program) (h2 : P.2.val = bytes c.tables) :
    ∃ T N, Reads P c T N ∧ Same T c ∧ NamesOf T N := by
  obtain ⟨l, -, hchk⟩ := Gen.compiles_checked.1 h
  obtain ⟨rfl, -, hck1, hck2, hck3, -, hck5⟩ := Gen.checked_ok hchk
  obtain ⟨v, T, hv, ht, hs⟩ := Gen.Bytes.load_tables hck1 hck2 hck3 rfl hck5
  obtain rfl : P.2 = v := Result.ok_injective ((vecOf_eq h2).symm.trans hv)
  obtain ⟨N, hN, hn⟩ := names_tot T
  exact ⟨T, N, ⟨h1, h2, by rw [deref_slice]; exact ht, hN⟩, hs, hn⟩

/-! ## What both theorems use -/

/-- The assumptions, for the loop. -/
structure Ctx {F : Type} (I : tool.Funs F) (funs : F) (sg : EnfflashVerified.Sig) (φ : MFOTL) (P : EnfflashVerified.Program) (M : EnfflashVerified.Meaning)
    (py : Option String) (fs : Bool) (s : Efc.Sig) (f : Efc.F String Unit) (c : Efc.Core.Compiled) (T : load.Tables) (N : tool.Names)
    (E : Finset (String × ℕ)) (φ' : EnfflashVerified.UFormula (Bridge.voc M (arityOf s) E)) : Prop where
  acc : Accepted py fs sg φ s f c
  reads : Reads P c T N
  same : Same T c
  names : NamesOf T N
  events : ∀ n k, IsEvent s n k → (n, k) ∈ E
  formula : Gen.formula (Bridge.meaning M s) E f = some φ'
  closed : φ'.fv = ∅
  enforced : Enforced (Bridge.meaning M s) E (host I funs T N) s c φ'

theorem ctx_of {F : Type} {I : tool.Funs F} {funs : F} {sg : EnfflashVerified.Sig} {φ : MFOTL} {P : EnfflashVerified.Program} {M : EnfflashVerified.Meaning}
    {py : Option String} {fs : Bool} (hc : CompilesTo py fs sg φ P) (hM : M.Ok) (hF : EnfflashVerified.Funs.Give I funs M) :
    ∃ χ s f c T N E φ', Bridge.Stronger sg φ χ ∧ Ctx I funs sg χ P M py fs s f c T N E φ' := by
  obtain ⟨Q, hQ, h1, h2⟩ := hc
  obtain ⟨χ, s, f, c, h, hw, rfl⟩ := Bridge.accepted hQ
  obtain ⟨T, N, hR, hS, hN⟩ := reads_of h.compiles h1 h2
  obtain ⟨hok, hgeq⟩ := Bridge.Accepted.meaning h hM
  obtain ⟨E, hE, φ', hφ, hcl, num, hnum, hall⟩ := Gen.enforces_upto h.compiles hok constsOk hgeq
  refine ⟨χ, s, f, c, T, N, E, φ', hw, h, hR, hS, hN, hE, hφ, hcl, hall _ ?_ (host_ok I funs T N)⟩
  have := byName_behaves (fn := M.fn) (agg := M.agg) ⟨hF.call, hF.aggregate⟩ (arityOf s) hS hN hnum
  rwa [meaning_eq] at this

section
variable {F : Type} {I : tool.Funs F} {funs : F} {sg : EnfflashVerified.Sig} {φ : MFOTL} {P : EnfflashVerified.Program} {M : EnfflashVerified.Meaning}
  {py : Option String} {fs : Bool} {s : Efc.Sig} {f : Efc.F String Unit} {c : Efc.Core.Compiled} {T : load.Tables} {N : tool.Names}
  {E : Finset (String × ℕ)} {φ' : EnfflashVerified.UFormula (Bridge.voc M (arityOf s) E)} (K : Ctx I funs sg φ P M py fs s f c T N E φ')
include K

/-- What is needed of the signature. -/
theorem Ctx.sees : Sees sg s c T E :=
  ⟨K.same, K.events, Bridge.has_iff K.acc, Bridge.isEvent_fits K.acc, K.acc.fits,
    fun d hd => (Bridge.decl_iff K.acc).1 (.inl ⟨d, hd, rfl, rfl⟩), Bridge.decl_of K.acc⟩

end

/-! ## The theorems -/

/-- **1. The output satisfies the policy.** -/
theorem enforces : Enforces := by
  intro py fs sg φ P M F I funs log ⟨hc, hM, hF, hprog⟩
  obtain ⟨χ, s, f, c, T, N, E, φ', hw, K⟩ := ctx_of hc hM hF
  obtain ⟨C, σ', hsat, hknown, hrun⟩ := core_enforces (sg := sg) K.reads K.enforced hprog
  have hlen : σ'.length = ⊤ := (hsat (fun _ => (.Bool false : Value)) 0).1
  have hdecl := fun i ev hev => (hknown i ev hev).imp (fun ⟨_, h⟩ => h.1) fun h => h
  have hfit : ∀ i, ∀ ev ∈ σ'.D i, FitsEv ev := fun i ev hev => Bridge.Accepted.fitsEv K.acc (hdecl i ev hev)
  obtain ⟨hcl, hφ⟩ := Bridge.Accepted.trace K.acc K.formula K.closed hlen hfit hsat
  have hn : Sharpen.Named (Efc.Pol.builtins ++ sg.events.map (·.event)) (ofTrace σ' hlen) := by
    intro i e he
    obtain ⟨ev, hev, he⟩ := he
    exact Bridge.Accepted.named K.acc (hdecl i ev hev) he
  obtain ⟨hcl, hφ⟩ : φ.fv = ∅ ∧ ∀ v i, φ.sat M (ofTrace σ' hlen) v i := ⟨(hw (M := M) hM hn).1 hcl, (hw (M := M) hM hn).2 hφ⟩
  refine ⟨hcl, ofTrace σ' hlen, hφ, fun label stops n t out h => ?_⟩
  obtain ⟨hnC, hn, htime, d, hbegun, hcor, rfl, hst⟩ := hrun label stops n t out h
  have hu : ∀ {m}, m < n → upto log C m = log m := fun hm => upto_lt log (hm.trans_le hnC)
  obtain ⟨h1, h2, h3, h4⟩ := outputs_ok K.sees hn.le htime hbegun hcor hst
  refine ⟨fun i p hp => ?_, h2, h3, fun m hm e he => h4 m hm e (by rw [hu hm]; exact he)⟩
  obtain ⟨D, h5, h6⟩ := h1 i p hp
  constructor
  · show σ'.τ i = _; unfold EfNew.Trace.τ; rw [h5]; rfl
  · show undb (σ'.D i) = _; unfold EfNew.Trace.D; rw [h5]; exact h6

/-- **2. The tool does not stop without a reason.** -/
theorem keepsRunning : KeepsRunning := by
  intro py fs sg φ P M F I funs log ⟨hc, hM, hF, hprog⟩ label stops
  obtain ⟨_, s, f, c, T, N, E, φ', -, K⟩ := ctx_of hc hM hF
  refine ⟨core_starts K.reads K.enforced label stops, fun n t out h => ?_⟩
  have hrep := byName_reports (I := I) (funs := funs) K.same K.names hF.ends
  have e : {e | (∃ f args, I.call funs f args = .fail e) ∨ (∃ op m rows, I.aggregate funs op m rows = .fail e) ∨ EnfflashCore.Stop e} =
      {e | (∃ f args, I.call funs f args = .fail e) ∨ ∃ op m rows, I.aggregate funs op m rows = .fail e} ∪ {e | EnfflashCore.Stop e} := by
    ext e; simp only [Set.mem_union, Set.mem_setOf_eq, or_assoc]
  rw [e] at hrep
  rcases core_runs K.reads K.same K.enforced hrep h with h1 | ⟨h1, a, args, h2, h3, -⟩ | ⟨h1, x, h2, h3⟩ | h1 | ⟨x, h1, h2⟩
  · exact .inl h1
  · obtain ⟨e, he, h4⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at h4
    refine .inr (.inl ⟨h1, e, he, fun h5 => h3 ?_⟩)
    rw [← h4.2]; exact (Bridge.has_name K.acc h4.1).1 h5
  · exact .inr (.inr (.inl ⟨h1, x, h3, h2⟩))
  · exact .inr (.inr (.inr (.inl h1)))
  · refine .inr (.inr (.inr (.inr ?_)))
    cases x <;> first | exact .inl h2 | exact .inr h2 | exact h1.elim

end EnfflashVerified.New
#print axioms EnfflashVerified.New.enforces
#print axioms EnfflashVerified.New.keepsRunning
