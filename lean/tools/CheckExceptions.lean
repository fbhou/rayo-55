import EdgeProofs.Gaps
import EdgeProofs.Templates
import EdgeProofs.Standards
import Proofs.Templates
open Rayo Rayo.Edge Rayo.BoundaryProofs

def main : IO Unit := do
  let data := ((← IO.FS.readFile "evidence55/solutions.dat").splitOn "\n").toArray
  let es := (templates ++ Proofs.templates.map Example.ofRef).toArray
  let ms := standards.toArray
  let mut bad := 0
  for i in [:exceptions.size] do
    let some b := exceptions[i]? | throw (IO.userError "missing formula")
    if !solveOne ms es data[i]! b then
      bad := bad+1
      if bad < 30 then IO.println s!"{i} {b.code} {data[i]!.take 18}"
  IO.println s!"{bad} failed of {exceptions.size}"
