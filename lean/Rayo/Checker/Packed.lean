import Rayo.Checker.Intervals

/-! The dictionary saves space for repeated short derivations. The soundness
theorem takes arbitrary dictionary and index bytes. We do not assume that
the external encoder, ordering, offsets, or record counts were correct. -/
namespace Rayo.Checker.Tape
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] [Images S] [Unions S]

def dictionary (s : String) : Array ByteArray :=
  ((s.splitOn "\n").map fun x => (x ++ "\n").toUTF8).toArray

def index (t : ByteArray) (p : Nat) : Nat × Nat :=
  let i := byte t p
  if i < 93 then (i,p+1)
  else (byte t (p+1)*8836 + byte t (p+2)*94 + byte t (p+3),p+4)

def consumer (aux : Auxiliary) (d : Array ByteArray) (t : ByteArray)
    (b : Block) (p : Nat) : Option Nat :=
  if p < t.size then
    let (i,q) := index t p
    d[i]?.bind fun u =>
      (record aux u b 0).bind fun r => if r == u.size then some q else none
  else none

theorem consumer_ok {aux} (h : Correct S aux) (d t b p q)
    (e : consumer aux d t b p = some q) : Avoids (S := S) b.holds := by
  unfold consumer at e
  split at e
  · split at e
    next i j eq =>
      obtain ⟨u,_,hu⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨r,he,_⟩ := Option.bind_eq_some_iff.mp hu
      exact record_ok h u b 0 r he
  · contradiction

def packed (a b : Nat) (bs : Array Block) (d t : String) :=
  rules.check (region a b) (consumer (lookup bs) (dictionary d) t.toUTF8) 0 == some t.toUTF8.size

theorem packed_ok {a b bs d t} (h : AllAvoid S bs) (p : packed a b bs d t) :
    Done S a b :=
  regional (Rules.tested (Rayo.sound S) _ _ (consumer_ok (lookup_ok h) (dictionary d) t.toUTF8)
    ⟨0,t.toUTF8.size,beq_iff_eq.mp p⟩)

end Rayo.Checker.Tape
