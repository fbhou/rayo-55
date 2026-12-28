import Rayo.Batch
import Rayo.Checker.Check

namespace Rayo.Checker.Tape
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] [Images S] [Unions S]

abbrev Auxiliary := ByteArray → Block → Nat → Option Nat
def Correct (S : Type u) [Frame S] (f : Auxiliary) :=
  ∀ t b p q, f t b p = some q → Avoids (S := S) b.holds

def reject : Auxiliary := fun _ _ _ => none

omit [Images S] [Unions S] in
theorem reject_ok (S : Type u) [Frame S] : Correct S reject := by
  intro t b p q h
  contradiction

def record (f : Auxiliary) (t : ByteArray) (b : Block) (p : Nat) : Option Nat :=
  let r := if byte t p == 0 then f t b (p+1) else check t b p
  r.bind fun q => if t[q]? == some 10 then some (q+1) else none

theorem record_ok {f} (h : Correct S f) (t b p q) (e : record f t b p = some q) :
    Avoids (S := S) b.holds := by
  unfold record at e
  dsimp only at e
  obtain ⟨u,hu,_⟩ := Option.bind_eq_some_iff.mp e
  split at hu
  · exact h _ _ _ _ hu
  · exact sound _ _ _ _ hu

def batchCheck (f : Auxiliary) (ss : List Shape) (t : ByteArray) :=
  rules.check ss (record f t) 0 == some t.size

theorem batch_ok {f ss t} (hf : Correct S f) (pass : batchCheck f ss t) :
    Rules.Tested S rules ss :=
  Rules.tested (Rayo.sound S) ss (record f t) (record_ok hf t)
    ⟨0,t.size,beq_iff_eq.mp pass⟩

/-- Independent diagnostics. This traverses past a failure to report other
bad records. It is never used as the premise of batch_ok. -/
def nextLine (t : ByteArray) (p : Nat) :=
  let rec go : Nat → Nat → Nat
    | 0, off => off
    | n+1, off => if t[off]? == some 10 then off+1 else go n (off+1)
  go (t.size-p) p

structure Report where
  pos : Nat := 0
  rows : Nat := 0
  gaps : Nat := 0
  failures : Nat := 0
  bad : Array String := #[]

def diagnosticStep (t : ByteArray) (b : Block) (r : Report) : Option Report :=
  let p := r.pos
  if byte t p == 0 then
    some {r with pos := nextLine t p, rows := r.rows+1, gaps := r.gaps+1}
  else match record reject t b p with
  | some q => some {r with pos := q, rows := r.rows+1}
  | none =>
    let bad := if r.failures < 30 then
        r.bad.push (toString r.rows ++ " " ++ toString p ++ " " ++ b.code)
      else r.bad
    some {pos := nextLine t p, rows := r.rows+1, gaps := r.gaps, failures := r.failures+1, bad}

def testReport (v : Header) (i : Nat) (t : ByteArray) :=
  (rules.check (batch v i) (diagnosticStep t) {}).getD ({} : Report)

end Rayo.Checker.Tape
