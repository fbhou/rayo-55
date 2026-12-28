import Rayo.Checker.Batch
open Rayo Rayo.Checker.Tape

def main (args : List String) : IO Unit := do
  for key in args do
    let parts := (key.replace "-" "_").splitOn "_"
    let [q,a,r,i] := parts.map String.toNat! | throw (IO.userError "bad batch")
    let t ← IO.FS.readBinFile (".build/cases/" ++ key ++ ".tape")
    let st ← IO.monoMsNow
    let rep := testReport (q,a,r) i t
    IO.println s!"{key} rows {rep.rows} gaps {rep.gaps} bad {rep.failures} pos {rep.pos}/{t.size} time {(← IO.monoMsNow)-st} ms"
    for b in rep.bad do IO.println b
    (← IO.getStdout).flush
