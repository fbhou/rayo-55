import Rayo.Edge.Bridge
open Rayo.Edge Rayo.Checker

def main (args : List String) : IO Unit := do
  let es := Tape.blocks (← IO.FS.readFile ".build/edge/gaps.dat")
  let src := ((← IO.FS.readFile ".build/edge/gaps.txt").splitOn "\n").toArray
  for file in args do
    if file == "classify" then
      let mut disconnected := 0
      let mut duplicated := 0
      let yes ← IO.FS.Handle.mk ".build/edge/general.yes" .write
      let no ← IO.FS.Handle.mk ".build/edge/general.left" .write
      for i in [:es.size] do
        let some b := es[i]? | throw (IO.userError "row missing")
        if Support.test b then
          disconnected := disconnected + 1
          yes.putStrLn s!"{i} s"
        else if marked b then
          duplicated := duplicated + 1
          yes.putStrLn s!"{i} m"
        else no.putStrLn s!"{i} {src[i]!}"
      yes.flush
      no.flush
      IO.println s!"{es.size} total, {disconnected} disconnected, {duplicated} via duplication"
    else
      let rule := if file.contains "proxy" then Rayo.Edge.proxy else readProof
      let mut count := 0
      let mut failed := 0
      for line in (← IO.FS.readFile file).splitOn "\n" do
        if line.isEmpty then continue
        let [idx,proof] := line.splitOn " " | throw (IO.userError "malformed row")
        let some b := es[idx.toNat!]? | throw (IO.userError "bad index")
        count := count+1
        if !Tape.intact rule proof b then
          failed := failed+1
          if failed < 20 then IO.println s!"{idx} failed"
      IO.println s!"{file} {count} records {failed} failed"
