import Rayo.Filters

/-! Untrusted output interface for the external certificate search.
No decoding assumption from this module enters the semantic proof. -/
namespace Rayo
namespace Block

def atomString (a : Atom) :=
  toString a.l ++ (if a.eq then "=" else "@") ++ toString a.r

def subcode : List (Nat × Nat × (Nat → Nat → Nat → List String)) →
    Nat → Nat → Nat → List String
  | [],_,_,_ => []
  | (k,r,f)::rest, par, v, i =>
    f par v i ++ subcode rest par (v+k) (i+r+1)

def codeLines (w : Env Nat) (parent start idx : Nat) : Block → List String
  | .mk k as cs =>
    let u := extendNames k start w
    let head := (if idx == 0 then "" else toString parent) ++ toString k ++ ":" ++
      String.join (as.map fun a => atomString (a.rename u))
    head :: subcode (cs.map fun c => (c.quant,c.negs,fun x y z => c.codeLines u x y z)) idx (start+k) (idx+1)

def code (b : Block) := String.intercalate "/" (b.codeLines (fun _ => 0) 0 1 0)

end Block

def count (R : Rules) (ss : List Shape) : Nat :=
  (R.check ss (fun _ v => some (v+1)) 0).getD 0

def output (R : Rules) (ss : List Shape) : Array String :=
  (R.check ss (fun b v => some (v.push b.code)) #[]).getD #[]

def bench (q a r : Nat) (shards : Nat := 1) (part : Nat := 0) (take : Nat := 0) : IO Unit := do
  let t ← IO.monoMsNow
  let raw := Shape.all q a r
  let ss := raw.zipIdx.filterMap fun (s,i) => if i%shards == part then some s else none
  let ss := if take > 0 then ss.take take else ss
  let m ← IO.monoMsNow
  let n := count rules ss
  IO.println s!"q{q} a{a} r{r} {part}/{shards} {ss.length}/{raw.length} shapes {m-t} ms {n} candidates {(← IO.monoMsNow)-m} ms"

end Rayo
