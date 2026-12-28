import Rayo.Checker.Lookup

namespace Rayo.Checker.Tape
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]

/-- One solution which cannot be a target ordinal is already enough. -/
def Sample.other (x : Sample) : Bool :=
  x.valid && match x.kind with
    | .ordinals => decide (x.i < 2)
    | .hereditary => x.i != 3 && x.i != 11

theorem Sample.other_ne {x : Sample} (h : x.other) (n : Nat) :
    (x.obj : S) ≠ num (n+2) := by
  intro e
  rcases x with ⟨kind,m,i⟩
  cases kind with
  | ordinals =>
    have eq := num_inj (S := S) (i := i) (j := n+2) e
    simp [other] at h
    omega
  | hereditary =>
    simp only [other,valid,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    have ht : i < 16 := by omega
    have v := compare_code ht (S := S) (n := n+2) e.symm
    match n with
    | 0 => exact h.2.1 v.symm
    | 1 => exact h.2.2 v.symm
    | n+2 =>
      change 20+n = i at v
      omega

variable [Images S] [Unions S]

def solo (t : ByteArray) (b : Block) (x : Sample) (p : Nat) :=
  if x.other then x.check t b p else none

theorem solo_ok {t b x p q} (h : solo t b x p = some q) : Avoids (S := S) b.holds := by
  unfold solo at h
  split at h
  · next ok =>
    have valid : x.valid := by
      unfold Sample.other at ok
      rw [Bool.and_eq_true] at ok
      exact ok.1
    exact fun n hu => Sample.other_ne ok n (hu.2 _ (Sample.ok valid h))
  · contradiction

def extra (t : ByteArray) (b : Block) (p : Nat) : Option Nat :=
  if byte t p == 5 then solo t b (sample t (p+1)) (p+4) else check t b p

theorem extra_ok : Correct S extra := by
  intro t b p q h
  unfold extra at h
  split at h
  · exact solo_ok h
  · exact sound _ _ _ _ h

def intact (f : Auxiliary) (s : String) (b : Block) :=
  let t := s.toUTF8
  !t.isEmpty && f t b 0 == some t.size

omit [Images S] [Unions S] in
theorem intact_ok {f : Auxiliary} {s b} (h : Correct S f) (e : intact f s b) :
    Avoids (S := S) b.holds := by
  simp only [intact,Bool.and_eq_true,beq_iff_eq] at e
  exact h _ _ _ _ e.2

end Rayo.Checker.Tape
