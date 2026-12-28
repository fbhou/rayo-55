import Rayo.Edge.Marked
import Rayo.Edge.Support
import Rayo.Edge.Survey
import Rayo.Checker.Alternative

namespace Rayo.Edge
open Rayo55 Rayo55.Frame Rayo55.Boundary Rayo.Checker
universe u
variable {S : Type u} [Frame S]

def Allowed (s : Tape.Sample) :=
  s.valid && match s.kind with
  | .ordinals => decide (s.i < 3)
  | .hereditary => s.i != 11

theorem alternative_ne {s : Tape.Sample} (h : Allowed s) (n : Nat) :
    (s.obj : S) ≠ num (n+3) := by
  intro e
  rcases s with ⟨k,m,i⟩
  cases k with
  | ordinals =>
    have eq := num_inj (S := S) (i := i) (j := n+3) e
    simp [Allowed] at h
    omega
  | hereditary =>
    simp only [Allowed,Tape.Sample.valid,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    have hi : i < 16 := by omega
    have v := compare_code hi (S := S) (n := n+3) e.symm
    cases n with
    | zero => exact h.2 v.symm
    | succ n => change 20+n = i at v;omega

def alt (s : Tape.Sample) (t : ByteArray) (b : Block) (p : Nat) :=
  if Allowed s then s.check t b p else none

def readProof (t : ByteArray) (b : Block) (p : Nat) :=
  let op := Tape.byte t p
  if op == 5 then alt (Tape.sample t (p+1)) t b (p+4)
  else if op == 6 then Tape.prove t (p+1) b (World.tail 3) 4 true
  else if op == 7 then Tape.range t b (Tape.byte t (p+1)) 3 (p+2)
  else Tape.check t b p

def Correct (S : Type u) [Frame S] (f : Tape.Auxiliary) :=
  ∀ t b p q, f t b p = some q → Larger (S := S) b.holds

variable [Images S] [Unions S]

theorem readProof_ok : Correct S readProof := by
  intro t b p q h
  simp only [readProof] at h
  split at h
  · unfold alt at h
    split at h
    · next ha =>
      have hv : (Tape.sample t (p+1)).valid := by
        unfold Allowed at ha
        rw [Bool.and_eq_true] at ha
        exact ha.1
      exact fun n hu => alternative_ne ha n (hu.2 _ (Tape.Sample.ok hv h))
    · contradiction
  split at h
  · apply Boundary.pos
    intro n
    have v := Tape.proved h (World.tail_ok S (k := 3) (m := n+3) (by decide) (by omega))
      (show 4 < 5 by decide)
    rw [World.tail_value] at v
    exact v
  split at h
  · exact Boundary.neg fun n => Tape.range_ok h (by decide) (n+3) (by omega)
  · exact weaker (Tape.sound _ _ _ _ h)

def general (b : Block) := Support.test b || marked b

theorem general_ok {b : Block} (h : general b) : Larger (S := S) b.holds := by
  rw [general,Bool.or_eq_true] at h
  exact h.elim (fun t => weaker (Support.test_ok t)) marked_ok

end Rayo.Edge
