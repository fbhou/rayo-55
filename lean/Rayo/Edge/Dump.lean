import Rayo.Edge.Schedule

namespace Rayo.Edge

def output (ss : List Shape) : Array String :=
  (check ss (fun b (v : Array String) => some (v.push b.code)) #[]).getD #[]

def dump (base : String) (part jobs : Nat) : IO Unit := do
  let mut offset := 0
  let mut total := 0
  for v in headers do
    let bs := batches v
    let mut i := 0
    for ss in bs do
      if offset % jobs == part then
        let key := codeOf v ++ "-" ++ toString i
        let file := base ++ "/" ++ key ++ ".txt"
        let t ← IO.monoMsNow
        let data := output ss
        IO.FS.withFile file .write fun f => do
          for line in data do f.putStrLn line
        total := total + data.size
        IO.println s!"{key} {bs.length} {ss.length} {data.size} {(← IO.monoMsNow)-t}"
        (←IO.getStdout).flush
      i := i+1
      offset := offset+1
  IO.println s!"total {offset} {total}"
end Rayo.Edge
