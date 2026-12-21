import Efc

open Efc

def main (args : List String) : IO UInt32 := do
  match args with
  | ["dump-sformula", f] =>
    match parseFormula (← IO.FS.readFile f) with
    | .ok φ => IO.println (toSexp φ).render; return 0
    | .error e => IO.eprintln e; return 1
  | _ => IO.eprintln "usage: efc dump-sformula FILE"; return 2
