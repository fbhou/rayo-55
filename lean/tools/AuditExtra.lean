import Rayo.Checker.Bridge
open Rayo Rayo.Checker.Tape

def main (args : List String) : IO Unit := do
  let es := blocks (← IO.FS.readFile "evidence/exceptions.dat")
  for file in args do
    let ls := (← IO.FS.readFile file).splitOn "\n"
    let rule := if file.contains "proxy" then proxy else extra
    let mut count := 0
    let mut failed := 0
    for line in ls do
      if line.isEmpty then continue
      let [idx,proof] := line.splitOn " " | throw (IO.userError "malformed evidence")
      let some b := es[idx.toNat!]? | throw (IO.userError "no row")
      count := count + 1
      if !intact rule proof b then
        failed := failed + 1
        if failed ≤ 10 then IO.println s!"{idx} failed"
    IO.println s!"{file} {count} certificates {failed} failed"
