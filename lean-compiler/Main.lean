import Efc

open Efc

def main (args : List String) : IO UInt32 := do
  match args with
  | ["dump-sformula", f] =>
    match parseFormula (← IO.FS.readFile f) with
    | .ok φ => IO.println (toSexp φ).render; return 0
    | .error e => IO.eprintln e; return 1
  | ["dump-formula", f] =>
    match parseFormula (← IO.FS.readFile f) >>= Formula.init with
    | .ok φ => IO.println (toSexp φ).render; return 0
    | .error e => IO.eprintln e; return 1
  | ["dump-convert", f] =>
    match parseFormula (← IO.FS.readFile f) >>= Formula.init >>= convertVars with
    | .ok φ => IO.println (toSexp φ).render; return 0
    | .error e => IO.eprintln e; return 1
  | _ => IO.eprintln "usage: efc dump-sformula|dump-formula FILE"; return 2
