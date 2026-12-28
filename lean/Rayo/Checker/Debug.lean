import Rayo.Checker.Lookup

/-! Diagnostics for search and translation. These functions are never used
in the statement or proof of completeness or checker soundness. -/
namespace Rayo.Checker.Tape

structure Trial where
  p : Nat := 0
  next : Nat := 0
  count : Nat := 0
  errors : Array String := #[]

def dry (data proto : ByteArray) (gaps : Array Block) : Nat → Trial → Trial
  | 0, r => r
  | k+1,r =>
    if r.p ≥ data.size then r else
    let (b,off) := blockAt proto 16 r.next
    let s := match record (lookup gaps) data b r.p with
    | some q => { r with p := q, next := off, count := r.count+1 }
    | none =>
      let e := toString r.count ++ " " ++ toString r.p ++ " " ++ toString r.next ++ " " ++ b.code
      { p := nextLine data r.p, next := off,count := r.count+1,errors := r.errors.push e }
    dry data proto gaps k s

def dryFile (base key : String) (gaps : Array Block) : IO Unit := do
  let name := base ++ "/" ++ key
  let t ← IO.FS.readBinFile (name ++ ".tape")
  let proto ← IO.FS.readBinFile (name ++ ".proto")
  let st ← IO.monoMsNow
  let r := dry t proto gaps t.size {}
  if r.p != t.size || r.next != proto.size then throw (IO.userError ("desynchronized " ++ key))
  IO.FS.withFile (name ++ ".err") .write fun out => do
    for line in r.errors do out.putStrLn line
  IO.println s!"{key} {r.count} {r.errors.size} {(← IO.monoMsNow)-st}"
  (←IO.getStdout).flush

end Rayo.Checker.Tape
