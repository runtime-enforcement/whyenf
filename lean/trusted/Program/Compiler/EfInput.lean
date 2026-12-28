/-
  **A `.ef` file for enfflash** (`--program`): the same five blocks as `compileBytes` (FFI.lean). The
  reader is `../../Ef/ReadEF.lean`. The path: `EfRead.read`, `EfRead.toSource`, then exactly what `EfLoad.Loads` says:
  `EfLoad.efLoad` and `Encode.checked (EfLoad.sig s)`.

  The Python: the file given with `--func` if any; otherwise the file's `pyinit` body; otherwise, for a file without
  either, a module made of its `fun` and `tfun` bodies.
-/
import trusted.Program.Compiler.Blocks
import Efc.EfLoad
import trusted.Ef.ReadEF
import Efc.ToSource

namespace Efc.EfInput
open Efc Efc.EF

/-- The program's own events, which the log may not contain (as `hidden` in `RunsEF.lean`). -/
def hidden (n : String) : Bool := n.startsWith "Cau_" || n.startsWith "Sup_"

/-- The parameter names in a header `fun f(x:int, y:str) : int {`. -/
def paramNames (header : String) : List String :=
  match header.splitOn "(" with
  | _ :: rest => match ("(".intercalate rest).splitOn ")" with
    | inside :: _ => if inside.trim.isEmpty then [] else
        (inside.splitOn ",").map fun p => ((p.splitOn ":").headD "").trim
    | [] => []
  | [] => []

/-- A body as the printer indents it, without the four spaces. -/
def dedent (b : String) : String :=
  "\n".intercalate ((b.splitOn "\n").map fun l => if l.startsWith "    " then (l.drop 4).toString else l)

/-- The `pyinit` body without the four spaces of the printer, if every line that is not blank has them (a file
    written before it indented `pyinit` has not). -/
def dedentAll (b : String) : String :=
  let ls := b.splitOn "\n"
  if ls.all fun l => l.trim.isEmpty || l.startsWith "    " then dedent b else b

/-- A header `fun f(…` or `sfun f(…`: a function's. -/
def isFun (header : String) : Bool := header.startsWith "fun " || header.startsWith "sfun "

/-- The name in a header `fun f(…`, `sfun f(…` or `tfun f {`. -/
def nameOf (header : String) : String :=
  let w := ((header.splitOn " ").drop 1).headD ""
  ((w.splitOn "(").headD "").trim

/-- A built-in must keep the tool's body, the one that the printer writes: the tool runs its own. -/
def builtinBodies (bodies : List (String × String)) : Except String Unit :=
  bodies.forM fun (h, b) =>
    if !isFun h then pure () else
    match builtinToPython (nameOf h) (paramNames h) with
    | some own => if (dedent b).trimRight == own.trimRight then pure () else
        let m := "is a built-in function, which the tool runs as it is; its body must be the one that `efc dump-ef` writes"
        throw s!"{nameOf h} {m}:\n{indentBody own}"
    | none => pure ()

/-- The Python block's parts: the module, the functions, the table functions. -/
def python (s : Src.Source) (bodies : List (String × String)) (py : Option String) :
    String × List FunDecl × List TFunDecl :=
  let funBodies := bodies.filter (isFun ·.1)
  let tfunBodies := bodies.filter (·.1.startsWith "tfun ")
  let funs : List FunDecl := s.funs.map fun (f, ts, r) =>
    let (ps, body) := match funBodies.find? (nameOf ·.1 == f) with
      | some (h, b) => (paramNames h, dedent b)
      | none => ((List.range ts.length).map (s!"x{·}"), "")
    let ps := if ps.length == ts.length then ps else (List.range ts.length).map (s!"x{·}")
    let body := match builtinToPython f ps with | some b => b | none => body
    { name := f, paramNames := ps, paramTypes := ts, ret := r, body }
  let tfuns : List TFunDecl := tfunBodies.map fun (h, b) => { name := nameOf h, body := dedent b }
  let ownDefs := (funs.filter fun f => (Sig.builtins.find? (·.1 == f.name)).isNone).map (fun f =>
      s!"def {f.name}({", ".intercalate f.paramNames}):\n{indentBody f.body}\n") ++
    tfuns.map fun t => s!"def {t.name}(rows):\n{indentBody t.body}\n"
  let module := match py, bodies.find? (·.1.startsWith "pyinit") with
    | some p, _ => p
    | none, some (_, b) => dedentAll b
    | none, none => "\n".intercalate ownDefs
  (module, funs, tfuns)

/-- The events that the program reads: in a guard or a filter. -/
partial def feEvents : Src.FE → List String
  | .lookup p _ => [p] | .and a b | .or a b => feEvents a ++ feEvents b | .not a => feEvents a | _ => []
def clauseEvents (c : Src.EClause) : List String :=
  c.patterns.flatten.filterMap (fun | .event p _ => some p | _ => none) ++ feEvents c.filter
def readEvents (s : Src.Source) : List String :=
  s.items.flatMap fun
    | .let_ _ _ _ c | .agg _ _ _ _ _ _ c => clauseEvents c
    | .table _ _ _ _ a r => clauseEvents a ++ (r.map clauseEvents).getD []
    | .rule _ _ _ _ _ c v => clauseEvents c ++ feEvents v
    | .sec _ => []

/-! ### Labels, for `--label`

The reader skips labels (`trusted/Ef/ReadEF.lean`). Their text is found here, apart: no theorem uses it. The tokens are
the reader's own (`EfRead.Read.lex` on the text that `EfRead.Read.cut` leaves); `labelTexts` finds the text of each label
token, skipping comments and strings as `lex` does. A label belongs to the item after it; an item begins after `;`,
after the `}` of a declaration, after a label, or at the start. The rules found so, section by section, must be those
that the reader returns: otherwise the file is refused, rather than showing labels shifted by one. -/

/-- The texts of the labels in `cs`, in their order (`@<text>` or `@name`). -/
partial def labelTexts : List Char → List String
  | [] => []
  | '/' :: '/' :: cs => labelTexts (cs.dropWhile (· != '\n'))
  | '"' :: cs => labelTexts ((cs.dropWhile (· != '"')).drop 1)
  | '@' :: '<' :: cs => String.ofList (cs.takeWhile (· != '>')) :: labelTexts ((cs.dropWhile (· != '>')).drop 1)
  | '@' :: cs => String.ofList (cs.takeWhile EfRead.Read.isId) :: labelTexts (cs.dropWhile EfRead.Read.isId)
  | _ :: cs => labelTexts cs

/-- The rules, section by section, each with its label (none if it has none). `prev`: the token before, and `cur` its
    text if it is a label; `labs`: the label texts not used yet. -/
def rulesOf : List EfRead.Read.K → Option EfRead.Read.K → Option String → List String → List (List (Option String)) →
    Except String (List (List (Option String)))
  | [], _, _, [], acc => pure (acc.reverse.map List.reverse)
  | [], _, _, _, _ => throw "the labels of the file cannot be told apart"
  | k :: ks, prev, cur, labs, acc =>
    let start := match prev with
      | none | some (.sym ";") | some (.sym "}") | some .lab => true | _ => false
    match k with
    | .lab => match labs with
      | l :: rest => rulesOf ks (some k) (some l) rest acc
      | [] => throw "the labels of the file cannot be told apart"
    | .id "section" => rulesOf ks (some k) none labs (if start then [] :: acc else acc)
    | .id "rule" =>
      if !start then rulesOf ks (some k) none labs acc else
      let here := if prev == some .lab then cur else none
      match acc with
      | sec :: secs => rulesOf ks (some k) none labs ((here :: sec) :: secs)
      | [] => throw "a rule before the first section"
    | _ => rulesOf ks (some k) none labs acc

/-- The labels of the rules of `s` (as `EfRead.read text` and `toSource` give it), section by section. -/
def labelsOf (text : String) (s : Src.Source) : Except String (List (List (Option String))) := do
  let (ls, _) := EfRead.Read.cut (text.splitOn "\n") none
  let t := "\n".intercalate ls
  let ks := ((← EfRead.Read.lex 1 t.toList).map (·.1))
  let labs := labelTexts t.toList
  if labs.length != (ks.filter (· == .lab)).length then throw "the labels of the file cannot be told apart"
  let found ← rulesOf ks none none labs []
  -- the rules that `read` returns, section by section
  let secs := (s.items.foldl (fun acc i => match i, acc with
      | .sec _, acc => 0 :: acc
      | .rule .., n :: acc => (n + 1) :: acc
      | _, acc => acc) []).reverse
  if found.map (·.length) != secs then
    throw "the labels of the rules cannot be matched with the rules (a label in a form that the reader takes \
      otherwise?); the file is refused rather than show labels shifted"
  pure found

/-- The five blocks of a `.ef` file, or the error. The labels only with `label` (`--label`): without it, they do not
    matter, and the file is not refused for them. -/
def load (text : String) (py : Option String) (label : Bool) :
    Except String (Core.Compiled × List UInt8 × List UInt8 × List (List (Option String))) := do
  let (P, bodies) ← EfRead.read text
  let s ← match EfRead.toSource P with
    | some s => pure s
    | none => throw "the program has something that the loader cannot hold (an internal error of enfflash)"
  builtinBodies bodies
  let sg := EfLoad.sig s
  -- what `EfLoad.Loads s c` says, and nothing else
  let l ← EfLoad.efLoad s
  let c ← Encode.checked sg l
  let (module, funs, tfuns) := python s bodies py
  let y := Encode.python module funs tfuns
  let x : Export := { compiled := c, pyPreamble := module, funs, tfuns, events := [],
                      declared := (s.events.filter (!hidden ·.1)).map fun (n, ts) => ⟨n, ts⟩ }
  pure (c, y, Types.block x sg (readEvents s), ← if label then labelsOf text s else pure [])

end Efc.EfInput
