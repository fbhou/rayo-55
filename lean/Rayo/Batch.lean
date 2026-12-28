import Rayo.Emit

/-! Work partition. Estimated work affects only where to start a new chunk. -/
namespace Rayo
open Rayo55 Rayo55.Frame
universe u

def binom (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => binom n k * (n-k) / (k+1)

def Shape.work (n : Nat) : Shape → Nat
  | .node k a cs =>
    let m := n+k
    let choices := m*(m-1) + n*(n-1)/2
    binom choices a * (cs.map (Shape.work m)).prod

def Shape.estimate (s : Shape) := if s.mixed then s.work 1 else 0

def splitFrom (cap : Nat) : List Shape → Nat → List Shape → List (List Shape)
  | [], _, cur => [cur.reverse]
  | s::ss, n, cur =>
    let t := s.estimate
    if n > 0 && n+t > cap then cur.reverse :: splitFrom cap ss t [s]
    else splitFrom cap ss (n+t) (s::cur)

def split (ss : List Shape) : List (List Shape) := splitFrom 10000000 ss 0 []

theorem splitFrom_flat (cap n : Nat) (ss cur : List Shape) :
    (splitFrom cap ss n cur).flatten = cur.reverse ++ ss := by
  induction ss generalizing cur n with
  | nil => simp [splitFrom]
  | cons s ss ih =>
    rw [splitFrom]
    split <;> simp [ih]

theorem split_flat (ss : List Shape) : (split ss).flatten = ss := by
  simp [split,splitFrom_flat]

abbrev Header := Nat × Nat × Nat

def casesOf (v : Header) := Shape.all v.1 v.2.1 v.2.2
def batches (v : Header) := split (casesOf v)
def batch (v : Header) (i : Nat) := (batches v)[i]?.getD []
def codeOf (v : Header) := toString v.1 ++ "_" ++ toString v.2.1 ++ "_" ++ toString v.2.2

variable {S : Type u} [Frame S] {R : Rules}

theorem batch_cover {v : Header}
    (h : ∀ i, i < (batches v).length → Rules.Tested S R (batch v i)) :
    Rules.Tested S R (casesOf v) := by
  intro b root w hs
  rw [←split_flat (casesOf v)] at hs
  obtain ⟨l,hl,hb⟩ := List.mem_flatten.mp hs
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hl
  exact h i hi b root w (by simp only [batch,batches,List.getElem?_eq_getElem hi,Option.getD_some];exact hb)

theorem header_cover
    (h : ∀ v ∈ Shape.headers, Rules.Tested S R (casesOf v)) :
    Rules.Tested S R Shape.schedule := by
  intro b root w hs
  obtain ⟨v,hv,hb⟩ := List.mem_flatMap.mp hs
  exact h v hv b root w hb

/-- The IO portion only supplies candidate text for the untrusted search.
The verified fold enumerates its own input. -/
def dump (base : String) (part jobs : Nat) : IO Unit := do
  let mut offset := 0
  let mut total := 0
  for v in Shape.headers do
    let bs := batches v
    let mut i := 0
    for ss in bs do
      if offset % jobs == part then
        let key := codeOf v ++ "-" ++ toString i
        let file := base ++ "/" ++ key ++ ".txt"
        let t ← IO.monoMsNow
        let data := output rules ss
        IO.FS.withFile file .write fun f => do
          for line in data do f.putStrLn line
        total := total + data.size
        IO.println s!"{key} {bs.length} {ss.length} {data.size} {(← IO.monoMsNow)-t}"
        (←IO.getStdout).flush
      i := i+1
      offset := offset+1
  IO.println s!"total {offset} {total}"

end Rayo
