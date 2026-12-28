import Rayo.Edge.Checks
import Rayo.Edge.Order
import Rayo.Checker.Bridge

namespace Rayo.Edge
open Rayo55 Rayo55.Frame Rayo55.Boundary Rayo.Checker
universe u
variable {S : Type u} [Frame S]

theorem via_ord {a b : Block} {p q : Bool} {ids}
    (h : compare a b .ordinal p q ids)
    (f : ∀ n, if p then a.holds (num (n+3) : S) else ¬a.holds (num (n+3) : S)) :
    Larger (S := S) b.holds := by
  have move (n : Nat) := compare_ok h (x := (num (n+3) : S)) ⟨n+3,rfl⟩ (f n)
  cases q
  · exact Boundary.neg move
  · exact Boundary.pos move

def direction (v : Nat) : Bool := v != 1 && v != 3 && v != 7

def cmp (v : Nat) (t : ByteArray) (p : Nat) (a b : Block) (goal : Bool) (ids : List Nat) :=
  if v == 4 then compare a b .unrestricted true true ids
  else if v == 5 then compare a b (Tape.sample t (p+1)).domain true true ids
  else compare a b .ordinal (direction v) goal ids

variable [Images S] [Unions S]

theorem viaTwo {t a s r off q b ids}
    (h : Tape.two t off a s r = some q)
    (c : compare a b .unrestricted true true ids) : Larger (S := S) b.holds := by
  obtain ⟨x,y,ne,hx,hy⟩ := Tape.two_points (S := S) h
  intro n u
  have bx : b.holds x := compare_ok c trivial hx
  have by' : b.holds y := compare_ok c trivial hy
  exact ne ((u.2 _ bx).trans (u.2 _ by').symm)

theorem viaAlt {t a s off q b ids}
    (h : alt s t a off = some q)
    (c : compare a b s.domain true true ids) : Larger (S := S) b.holds := by
  unfold alt at h
  split at h
  · next hv =>
    have ok : s.valid := by
      unfold Allowed at hv
      rw [Bool.and_eq_true] at hv
      exact hv.1
    have v : b.holds (s.obj : S) := compare_ok c s.domain_holds (Tape.Sample.ok ok h)
    exact fun n u => alternative_ne hv n (u.2 _ v)
  · contradiction

theorem viaTape {t a p q b output ids}
    (valid : readProof t a p = some q)
    (cm : cmp (Tape.byte t p) t p a b output ids) : Larger (S := S) b.holds := by
  generalize h : Tape.byte t p = op at cm
  simp only [readProof,Tape.check,Tape.dispatch,h] at valid
  match op with
  | 1 =>
    apply via_ord (a := a) (p := false) (q := output) (ids := ids) cm
    intro n
    have k := Tape.refuted (t := t) (p := p+1) (b := a) (w := World.generic) (i := 2)
      valid (World.generic_ok S (n+1)) (show 2 < 3 by decide)
    rw [World.generic_value] at k
    exact k
  | 2 =>
    apply via_ord (a := a) (p := true) (q := output) (ids := ids) cm
    intro n
    have k := Tape.proved (t := t) (p := p+1) (b := a) (w := World.generic) (i := 2)
      valid (World.generic_ok S (n+1)) (show 2 < 3 by decide)
    rw [World.generic_value] at k
    exact k
  | 3 =>
    apply via_ord (a := a) (p := false) (q := output) (ids := ids) cm
    intro n
    exact Tape.range_ok (t := t) (b := a) (d := Tape.byte t (p+1)) (p := p+1+1)
      (k := 2) valid (by decide) (n+3) (by omega)
  | 4 =>
    exact viaTwo (t := t) (a := a) (off := p+1+6) (s := Tape.sample t (p+1))
      (r := Tape.sample t (p+1+3)) (ids := ids) valid cm
  | 5 =>
    exact viaAlt (t := t) (a := a) (off := p+4) (s := Tape.sample t (p+1))
      (ids := ids) valid cm
  | 6 =>
    apply via_ord (a := a) (p := true) (q := output) (ids := ids) cm
    intro n
    have k := Tape.proved (t := t) (p := p+1) (b := a) (w := World.tail 3) (i := 4)
      valid (World.tail_ok S (k := 3) (m := n+3) (by decide) (by omega)) (show 4 < 5 by decide)
    rw [World.tail_value] at k
    exact k
  | 7 =>
    apply via_ord (a := a) (p := false) (q := output) (ids := ids) cm
    intro n
    exact Tape.range_ok (t := t) (b := a) (d := Tape.byte t (p+1)) (p := p+2)
      (k := 3) valid (by decide) (n+3) (by omega)
  | 0 | _+8 => contradiction

def proxy (t : ByteArray) (b : Block) (p : Nat) : Option Nat :=
  let output := Tape.byte t p == 1
  let ids := Tape.names t (p+1)
  let (a,r) := Tape.blockAt t 16 ids.2
  if cmp (Tape.byte t r) t r a b output ids.1 then readProof t a r else none

theorem proxy_ok : Correct S proxy := by
  intro t b p q h
  unfold proxy at h
  dsimp only at h
  split at h
  · next ht => exact viaTape h ht
  · contradiction

end Rayo.Edge
