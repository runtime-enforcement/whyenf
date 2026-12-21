import Efc

open Efc

/-- Print a stage of the compiler, or the error. -/
def emit {α} [ToSexp α] : Except String α → IO UInt32
  | .ok x => do IO.println (toSexp x).render; return 0
  | .error e => do IO.eprintln e; return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | stage :: f :: rest =>
    let src ← IO.FS.readFile f
    let sg ← match rest with
      | sf :: _ => pure (parseSig (← IO.FS.readFile sf))
      | [] => pure (.ok Sig.initial)
    let sφ := parseFormula src
    match stage with
    | "dump-sformula" => emit sφ
    | "dump-formula" => emit (sφ >>= Formula.init)
    | "dump-convert" => emit (sφ >>= Formula.init >>= convertVars)
    | "dump-typed" => emit (do typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars))
    | "dump-prepull" =>
      let n := ((← IO.getEnv "PREPULL_N").bind String.toNat?).getD 8
      emit (do prepull true (n := n) (← typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars)))
    | "dump-ef" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      let py ← match rest with
        | _ :: pf :: _ => some <$> IO.FS.readFile pf
        | _ => pure none
      let nf := (do
        let sg ← sg
        let lf ← lformula fixSince true (← typeFormula sg (← sφ >>= Formula.init >>= convertVars))
        let nf ← Enf.enforce sg Span.zero true lf
        pure (sg, nf))
      match nf with
      | .error e => IO.eprintln e; return 1
      | .ok (sg, nf) =>
        match ← (Enf.extract sg nf).run with
        | .error e => IO.eprintln e; return 1
        | .ok t =>
          match EF.compile sg py t >>= EF.Program.toString with
          | .ok s => IO.print s; return 0
          | .error e => IO.eprintln e; return 1
    | "dump-tnformula" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      let nf := (do
        let sg ← sg
        let lf ← lformula fixSince true (← typeFormula sg (← sφ >>= Formula.init >>= convertVars))
        let nf ← Enf.enforce sg Span.zero true lf
        pure (sg, nf))
      match nf with
      | .error e => IO.eprintln e; return 1
      | .ok (sg, nf) =>
        match ← (Enf.extract sg nf).run with
        | .ok t => IO.println (toSexp t).render; return 0
        | .error e => IO.eprintln e; return 1
    | "dump-nformula" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      emit (do
        let sg ← sg
        let lf ← lformula fixSince true (← typeFormula sg (← sφ >>= Formula.init >>= convertVars))
        Enf.enforce sg Span.zero true lf)
    | "dump-lformula" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      emit (do lformula fixSince true (← typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars)))
    | _ => IO.eprintln s!"unknown stage {stage}"; return 2
  | _ => IO.eprintln "usage: efc dump-STAGE FORMULA [SIG]"; return 2
