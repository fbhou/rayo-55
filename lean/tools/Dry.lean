import Rayo.Checker.Debug
open Rayo.Checker.Tape

def main (args : List String) : IO Unit := do
  match args with
  | dir::keys =>
    let g := blocks (← IO.FS.readFile (dir ++ "/gaps.dat"))
    for key in keys do dryFile dir key g
  | _ => throw (IO.userError "expected directory and batch names")
