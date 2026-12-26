/-
  **What enfflash gets from the compiler**: one block of bytes (`compileBytes`). `enfflash/src/lean_ffi.rs`
  splits it; `enfflash/core/src/load.rs` reads the tables and the program. And, for `--complexity`, the
  text of `efc complexity` (`complexityBytes`; an estimate, which no theorem covers).
-/
import Efc.Export
import Efc.Pol
import Efc.Types
import Efc.Graphs
import Efc.Explain
import Efc.EfInput

namespace Efc

/-- **The binary's verified compilation**: `Pol.compileToWith` (what the theorem calls `CompilesTo`) on the policy as the
    theorem has it (`Pol.desugar` of the parser's formula), with the signature as the theorem has it. Its program and its
    tables are what the tool runs. The rest of the result (the Python preamble, the declarations, the labels) is
    `compileWith`'s on the same policy (`resugar`), with the same extraction (run once): its bytes must be the same. -/
def polVerified : Verified := fun ex pyo fs sg text f => do
  let cache ← IO.mkRef (none : Option (Except String Enf.TNFormula))
  let ex' := fun nf => do
    match ← cache.get with
    | some r => pure r
    | none => let r ← ex nf; cache.set (some r); pure r
  match Pol.desugar f with
  | .error e => pure (.error e)
  | .ok φ =>
    let psg : EnfflashVerified.Sig := { events := Pol.sigEvents sg, text := text }
    match ← Pol.compileToWith ex' pyo fs psg φ with
    | .error e => pure (.error e)
    | .ok (p, t) =>
      match Pol.resugar φ with
      | .error e => pure (.error e)
      | .ok f' => match ← compileWith ex' pyo fs sg f' with
        | .error e => pure (.error e)
        | .ok (o, c) =>
          -- The declarations and the labels come from this second path; this check keeps them consistent with the proved
          -- one (`compileToWith`). Both are the same function on the same policy and the same extraction, so a refusal
          -- here would be a bug in the compiler, not in the policy.
          if c.program == p && c.tables == t then return .ok (o, c)
          else return .error "the compiler gave two programs for one policy (a bug of the compiler)"

/-- The result of `compileExportWith polVerified` as bytes: `0` and the message in UTF-8, or `1` and the five blocks
    (tables, program and Python of `Encode`, the types of `Types`, and the rules' labels for `--label`), each after
    its length in eight bytes. -/
@[export efc_compile_bytes]
def compileBytes (formula sig py : String) (hasPy fixSince unverified : UInt8) : IO ByteArray := do
  match ← compileExportWith polVerified formula sig py hasPy fixSince unverified with
  | .error e =>
    let e := Explain.explain formula sig (fixSince != 0) (unverified != 0) e
    pure ⟨(0 :: e.toUTF8.toList).toArray⟩
  | .ok x =>
    let t := x.compiled.tables
    let p := x.compiled.program
    let y := Encode.python x.pyPreamble x.funs x.tfuns
    let z := Types.block x (match parseSig sig with | .ok sg => sg | .error _ => [])
      (match parseFormula formula with | .ok f => Types.applied f | .error _ => x.declared.map (·.name))
    let w := Bytes.list (Bytes.list (Bytes.opt Bytes.str)) x.labels
    pure ⟨(1 :: (Bytes.le 8 t.length ++ (t ++ (Bytes.le 8 p.length ++ (p ++ (Bytes.le 8 y.length ++ (y ++
      (Bytes.le 8 z.length ++ (z ++ (Bytes.le 8 w.length ++ w)))))))))).toArray⟩

/-- The result of extraction, or the error (`efc complexity`, `edg-dot`, … and `complexityBytes`). -/
def extracted (fixSince : Bool) (sg : Except String Sig) (sφ : Except String SFormula) (drop := true) :
    IO (Except String (Sig × Enf.TNFormula)) := do
  let nf := (do
    let sg ← sg
    let lf ← lformula fixSince drop (← typeFormula sg (← sφ >>= Formula.init >>= convertVars ∘ simpFirst))
    let nf ← Enf.enforce sg Span.zero true lf
    pure (sg, nf))
  match nf with
  | .error e => return .error e
  | .ok (sg, nf) => return (← (Enf.extract sg nf).run).map (sg, ·)

/-- A `.ef` file (`--program`), as bytes in the form of `compileBytes`: `0` and the message, or `1` and the five
    blocks. The types block lists the file's events; `py` is the file of `--func`, if `hasPy`. The labels block is
    empty unless `label` (`--label`): only then are the labels looked for, and a file refused if they cannot be told. -/
@[export efc_load_ef_bytes]
def loadEfBytes (text py : String) (hasPy label : UInt8) : IO ByteArray := do
  match EfInput.load text (if hasPy != 0 then some py else none) (label != 0) with
  | .error e => pure ⟨(0 :: e.toUTF8.toList).toArray⟩
  | .ok (c, y, z, labels) =>
    let t := c.tables
    let p := c.program
    let w := Bytes.list (Bytes.list (Bytes.opt Bytes.str)) labels
    pure ⟨(1 :: (Bytes.le 8 t.length ++ (t ++ (Bytes.le 8 p.length ++ (p ++ (Bytes.le 8 y.length ++ (y ++
      (Bytes.le 8 z.length ++ (z ++ (Bytes.le 8 w.length ++ w)))))))))).toArray⟩

/-- What `efc complexity` prints, as bytes in the form of `compileBytes`: `0` and the message, or `1` and the
    text. The policy need not be in the verified fragment. -/
@[export efc_complexity_bytes]
def complexityBytes (formula sig py : String) (hasPy fixSince : UInt8) : IO ByteArray := do
  let r ← match ← extracted (fixSince != 0) (parseSig sig) (parseFormula formula) with
    | .error e => pure (.error e)
    | .ok (sg, t) => pure (EF.complexityReport <$> EF.compileChecked sg (if hasPy != 0 then some py else none) t)
  pure ⟨match r with
    | .error e => (0 :: e.toUTF8.toList).toArray
    | .ok s => (1 :: s.toUTF8.toList).toArray⟩

end Efc
