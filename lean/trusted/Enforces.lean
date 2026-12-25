/-
  **What the compiler and the engine guarantee** (`Enforces`). If the compiler accepts a policy, then
  Algorithm 1 of the paper, run with the engine's `react` as `μ` and `act` as `ν`, outputs only prefixes
  of infinite traces that satisfy the policy at every time-point. `README.md` says in which order to read
  this folder, and lists the code outside it that is trusted.

  In the paper (§2.3) an enforcer is sound if its output satisfies the formula at the first time-point, for
  finite and infinite inputs; here at every time-point, for infinite inputs.

  The fragment that the theorem covers is what `Compiles` accepts. Its checks need not be
  read: if they reject a policy there is no program, and if they accept one the theorem holds for it.

  Trusted to match other code, by hand:
  * the parsers: that `f` and `sg` are what the texts of the policy and the signature say;
  * `create` is `enfflash/src/lean_ffi.rs`; `input`, `react`, `act`, `visible` and `enforcer` are what
    `enfflash/src/core_engine.rs` does around the engine. That loop also handles `tick()` and adds the
    events `tp(i)` and `ts(τ)`: here `tp` and `ts` are events of the input as the others, and the claim
    holds whatever they are. The loop itself is the subject of a second theorem, `Verified`
    (`lean/proofs/Spec/Verified.lean`);
  * Aeneas: that the engine's functions here are the Rust ones.

  Limits:
  * once the engine has stopped (`s ≠ .stopped →`), nothing is claimed about the output after that `k`;
    what it put out before is covered by the smaller `k`;
  * no claim that the engine returns (it may fail, as on a timestamp beyond `u64`, or not end), nor
    that it changes no more than needed (transparency);
  * every call of a function, built-in or the user's, returns the value that `M` gives it (`Behaves`).
    The tool does not always do so: division by zero stops it, and floating-point sums depend on the
    order of the rows (`README.md`, limits 1 and 2);
  * `Behaves` also says what the host does on function numbers that are not in the program and on
    wrong numbers of arguments (`None`), where the Rust host does something else (it may panic). That
    the engine never makes such calls is not proved.
-/
import trusted.Engine
import Efc.Export

namespace EnfflashVerified

namespace Named
open Paper Aeneas Aeneas.Std enfflash_core

variable (M : Meaning) (H : Host) (sg : Efc.Sig) (l : Efc.Core.Loaded)

/-- What the numbers of the engine's functions and operators stand for: the name and the number of
    arguments of each function, and the numbers of columns that each operator takes and gives. -/
structure Numbers where
  fn : ℕ → String × ℕ
  op : ℕ → ℕ × ℕ

/-- `num` is what the program says: the table of functions, with their arities, and the columns
    with which each aggregation uses its operator. (It is free on the numbers that `l` does not use.) -/
structure Numbers.Of (num : Numbers) : Prop where
  fn : ∀ k n, l.calls[k]? = some n → num.fn k = (n, M.arity n)
  op : ∀ p k args groups vars c, Efc.Core.Def.agg p k args groups vars c ∈ l.prog.defs →
    num.op k = (args.length, (Efc.Check.width l.rels p).getD 0 - groups.length)

/-- The functions that the engine calls behave as `M` says, on all arguments: an ideal host. -/
structure Behaves (num : Numbers) : Prop where
  /-- A function gives its value (`None` on a wrong number of arguments). -/
  call : ∀ f (args : Row), H.calls.call H.funs f args =
    .ok (if args.val.length = (num.fn f.val).2 then some (M.fn (num.fn f.val).1 args.val) else none)
  /-- A test holds if its comparison gives `1` on its two arguments. -/
  check : ∀ f (args : Row), ∃ b, H.calls.check H.funs f args = .ok b ∧
    (b = true ↔ ∃ op x y, l.tests[f.val]? = some op ∧ args.val = [x, y] ∧ M.fn (opFn op) [x, y] = .int 1)
  /-- An aggregation, if it returns, gives the rows of its value, in any order. -/
  aggregate : ∀ f (rows : alloc.vec.Vec Row) (X : Multiset (Fin (num.op f.val).1 → V)),
    X.map some = ((rows.val.map fun r => toVec (num.op f.val).1 r.val : List _) : Multiset _) →
    ∀ out, H.calls.aggregate H.funs f rows = .ok out → ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔
      ∃ op, l.operators[f.val]? = some op ∧ ∃ w ∈ M.agg op _ (num.op f.val).2 X, r = List.ofFn w

/-- What the functions must satisfy, built-in or the user's: they have the arities the signature declares,
    `eq` is equality, `geq` holds of natural numbers only if the first is not smaller, and the functions declared
    strict decrease some order in which no value has infinitely many below it. -/
structure Meaning.Ok : Prop where
  arity : ∀ g fn, sg.find? g = some (.func fn) → M.arity g = fn.arity
  eq : ∀ x y, M.fn "eq" [x, y] = .int 1 ↔ x = y
  geq : ∀ a b : ℕ, M.fn "geq" [.int a, .int b] = .int 1 → b ≤ a
  strict : ∃ le : V → V → Prop, (∀ a b c, le a b → le b c → le a c) ∧ (∀ d, {d' | le d' d}.Finite) ∧
    ∀ g fn, sg.find? g = some (.func fn) → fn.strict = true → ∀ args : List V, args.length = fn.arity →
      ∃ a ∈ args, le (M.fn g args) a

/-- **The compiler and the engine enforce the policy.** -/
def Enforces : Prop :=
  ∀ (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula) (l : Efc.Core.Loaded),
  -- the compiler accepts the policy `f` and gives the program `l`
  Efc.Compiles py fixSince sg f l →
  -- the functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : Meaning, M.Ok sg → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  -- the policy is a closed formula `φ`, over events `E` that include the signature's
  ∃ E : Finset (String × ℕ), (∀ n p, sg.find? n = some (.pred p) → (n, p.arity) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of M l ∧
  ∀ H : Host, Behaves M H l num →
  ∀ ord : ℕ → DB (voc M E).toSignature → List (Event (voc M E).toSignature),
    (∀ n D, D.Finite → ∀ ev, ev ∈ ord n D ↔ ev ∈ D) →
  -- every infinite input trace of events that the signature declares, with that number of arguments
  ∀ ρ : Trace (voc M E).toSignature, ρ.length = ⊤ →
    (∀ i, ∀ ev ∈ ρ.D i, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2) →
  -- Algorithm 1, as long as the engine's calls return, outputs a prefix of a trace that satisfies `φ`
  -- at every time-point
  ∃ σ' : Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Val.empty i) ∧
    ∀ k, ∃ s σ, (enforcer M E H sg l ord).run ρ k = some (s, σ) ∧ s ≠ .illegal ∧
      (s ≠ .stopped → ∀ i x, σ.seq.get? i = some x → σ'.seq.get? i = some x)

end Named

end EnfflashVerified
