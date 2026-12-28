/-
  **Hosts whose calls all return.** `Ideal.Behaves` and `Ideal.Enforces` are `Behaves` and `Enforces` as they
  were in `trusted/` until its `Behaves` allowed calls that do not return. They say less than those of `OnLoaded`. The proof still goes through them: `enforces_of` (`Proof/Named/Enforces.lean`) proves
  `Ideal.Enforces`, and `enforces_of_ideal` (`Proof/Named/RealHost.lean`) gives `Enforces` from it.
-/
import Spec.OnLoaded
import EnfflashCore.Partial

namespace EnfflashVerified.Gen.OnLoaded.Ideal
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Aeneas Aeneas.Std enfflash_core
open EnfflashVerified.EfNew (Trace runA proLoop proRange iter)

variable {V : Type} [Vals V]

variable (M : Meaning V) (H : Host V) (l : Efc.Core.Loaded)

/-- Every call of a function returns, with the value that `M` gives. -/
structure Behaves (num : Numbers) : Prop where
  /-- A function gives its value (`None` on a wrong number of arguments). -/
  call : ∀ f (args : Row V), num.dom.fn f.val → H.calls.call H.funs f args =
    .ok (if args.val.length = (num.fn f.val).2 then some (M.fn (num.fn f.val).1 args.val) else none)
  /-- A test holds if its comparison gives `1` on its two arguments. -/
  check : ∀ f (args : Row V), num.dom.test f.val → ∃ b, H.calls.check H.funs f args = .ok b ∧
    (b = true ↔ ∃ op x y, l.tests[f.val]? = some op ∧ args.val = [x, y] ∧ M.fn (opFn op) [x, y] = Vals.of (.int 1))
  /-- An aggregation, if it returns, gives the rows of its value, in any order. -/
  aggregate : ∀ f (rows : alloc.vec.Vec (Row V)),
    (∀ r ∈ rows.val, r.val.length = (num.op f.val).1) →
    ∀ out, H.calls.aggregate H.funs f rows = .ok out → ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔
      ∃ op, l.operators[f.val]? = some op ∧ r ∈ M.agg op (num.op f.val).1 (num.op f.val).2 (rows.val.map (·.val) : List (List V)) ∧
        r.length = (num.op f.val).2
  /-- An aggregation returns, or fails because a size is beyond 64 bits. -/
  returns : ∀ f (rows : alloc.vec.Vec (Row V)), num.dom.op f.val → EnfflashCore.Ret (H.calls.aggregate H.funs f rows) fun _ => True

variable (V) in
/-- The statement for hosts whose calls all return. -/
def Enforces : Prop :=
  ∀ (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula) (l : Efc.Core.Loaded),
  -- the compiler accepts the policy `f` and gives the program `l`
  Compiles py fixSince sg f l →
  -- the user's functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : (Meaning V), M.Ok sg → M.Geq → ConstsOk V →
  -- the policy is a closed formula `φ`, over events `E` that include the signature's
  ∃ E : Finset (String × ℕ), (∀ n p, sg.find? n = some (.pred p) → (n, p.arity) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of M l ∧
  ∀ H : (Host V), Behaves M H l num →
  ∀ ord : ℕ → DB (voc M E).toSignature → List (Draft.Event (voc M E).toSignature),
    (∀ n D, D.Finite → ∀ ev, ev ∈ ord n D ↔ ev ∈ D) →
  -- every infinite input trace of events of the signature
  ∀ ρ : Trace (voc M E).toSignature, ρ.length = ⊤ →
    (∀ i, ∀ ev ∈ ρ.D i, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2) →
  -- Algorithm 1, as long as the engine's calls return, outputs a prefix of a trace that satisfies `φ`
  -- at every time-point
  ∃ σ' : Trace (voc M E).toSignature, (∀ v i, φ.satTr σ' v i) ∧
    ∀ k, ∃ s σ, runA (enforcer M E H sg l ord) ρ k = some (s, σ) ∧ s ≠ .illegal ∧
      (s ≠ .stopped → ∀ i x, σ.seq.get? i = some x → σ'.seq.get? i = some x)

/-- Such a host behaves as the present `Behaves` asks. -/
theorem Behaves.weaken {M : Meaning V} {H : Host V} {l : Efc.Core.Loaded} {num : Numbers} (h : Behaves M H l num)
    (hD : num.dom = {}) :
    OnLoaded.Behaves M H l num where
  call f args r hr := (Result.ok_injective ((h.call f args (by rw [hD]; trivial)).symm.trans hr)).symm
  check f args b hb := by
    obtain ⟨b', h1, h2⟩ := h.check f args (by rw [hD]; trivial)
    cases Result.ok_injective (h1.symm.trans hb); exact h2
  aggregate := h.aggregate

/-- The present statement implies the one for such hosts. -/
theorem of_enforces (h : OnLoaded.Enforces V) : Enforces V := by
  intro py fs sg f l hc M hM hge hfl
  obtain ⟨E, hE, φ, h1, h2, num, h3, h4⟩ := h py fs sg f l hc M hM hge hfl
  exact ⟨E, hE, φ, h1, h2, { num with dom := {} }, ⟨h3.fn, h3.op, h3.opOf⟩, fun H hH =>
    have w := hH.weaken rfl
    h4 H ⟨w.call, w.check, w.aggregate⟩⟩

end EnfflashVerified.Gen.OnLoaded.Ideal
