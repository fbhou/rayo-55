import Rayo.Matrix
import Rayo.Checker.Alternative

namespace Rayo.Checker.Tape
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] [Images S] [Unions S]

def bridge (src dest : Block) (d : Diagram.Domain) (input output : Bool) :=
  Diagram.implies d (oriented input src) (oriented output dest)

omit [Images S] [Unions S] in
theorem bridge_ok {a b : Block} {d : Diagram.Domain} {input output : Bool}
    (h : bridge a b d input output) {x : S} (hx : d.holds x)
    (f : if input then a.holds x else ¬a.holds x) :
    if output then b.holds x else ¬b.holds x :=
  (oriented_iff output b x).mp (Diagram.transfer h hx ((oriented_iff input a x).mpr f))

omit [Images S] [Unions S] in
theorem move_ord {a b : Block} {input output : Bool}
    (h : bridge a b .ordinal input output)
    (f : ∀ n, if input then a.holds (num (n+2) : S) else ¬a.holds (num (n+2) : S)) :
    Avoids (S := S) b.holds := by
  have mv (n : Nat) := bridge_ok h (x := (num (n+2) : S)) ⟨n+2,rfl⟩ (f n)
  cases output
  · exact never mv
  · exact always mv

theorem two_points {t p b s r q} (h : two t p b s r = some q) :
    ∃ x y : S, x ≠ y ∧ b.holds x ∧ b.holds y := by
  unfold two at h
  split at h
  · next good =>
    simp only [Bool.and_eq_true,bne_iff_ne] at good
    obtain ⟨u,h1,h2⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨s.obj,r.obj,?_,Sample.ok good.1.1 h1,Sample.ok good.1.2 h2⟩
    intro e
    apply good.2
    simp only [Sample.valid,Bool.and_eq_true,decide_eq_true_eq] at good
    exact Basis.label_eq (by omega) (by omega) e
  · contradiction

def Sample.domain (x : Sample) : Diagram.Domain :=
  if x.i == 0 then .zero else .unrestricted

omit [Images S] [Unions S] in
theorem Sample.domain_holds (x : Sample) : x.domain.holds (x.obj : S) := by
  unfold domain
  split
  · next he =>
    rcases x with ⟨kind,n,i⟩
    have hi : i = 0 := beq_iff_eq.mp he
    subst i
    cases kind
    · rfl
    · exact hf_zero
  · exact trivial

def transferable (v : Nat) (t : ByteArray) (p : Nat) (a b : Block) (goal : Bool) :=
  if v == 4 then bridge a b .unrestricted true true
  else if v == 5 then bridge a b (sample t (p+1)).domain true true
  else bridge a b .ordinal (v == 2) goal

theorem bridge_tape {t a b p q pos}
    (valid : extra t a p = some q)
    (cmp : transferable (byte t p) t p a b pos) :
    Avoids (S := S) b.holds := by
  unfold extra at valid
  unfold transferable at cmp
  split at valid
  · next v5 =>
    have n4 : ¬(byte t p == 4) = true := by have := beq_iff_eq.mp v5; simp [this]
    rw [ite_eq_right n4,ite_eq_left v5] at cmp
    unfold solo at valid
    split at valid
    · next good =>
      let s := sample t (p+1)
      have ok : s.valid := by
        unfold Sample.other at good
        rw [Bool.and_eq_true] at good
        exact good.1
      have mv : b.holds (s.obj : S) := bridge_ok cmp (s.domain_holds) (Sample.ok ok valid)
      exact fun n hu => Sample.other_ne good n (hu.2 _ mv)
    · contradiction
  · next n5 =>
    unfold check dispatch at valid
    split at cmp
    · next v4 =>
      have eq := beq_iff_eq.mp v4
      simp only [eq] at valid
      have two : ∃ x y : S, x ≠ y ∧ a.holds x ∧ a.holds y := two_points valid
      obtain ⟨x,y,e,hx,hy⟩ := two
      intro n hu
      have bx : b.holds x := bridge_ok cmp trivial hx
      have by' : b.holds y := bridge_ok cmp trivial hy
      exact e ((hu.2 _ bx).trans (hu.2 _ by').symm)
    · next n4 =>
      apply move_ord (S := S) cmp
      intro n
      split at valid
      · next v1 =>
        have eq := beq_iff_eq.mp v1
        have h := refuted valid (World.generic_ok S n) (show 2 < 3 by decide)
        rw [World.generic_value] at h
        simpa [eq]
      split at valid
      · next v2 =>
        have h := proved valid (World.generic_ok S n) (show 2 < 3 by decide)
        rw [World.generic_value] at h
        simpa [v2]
      · next n2 =>
        split at valid
        · have h : ¬a.holds (num (n+2) : S) := range_ok valid (Nat.le_refl 2) _ (by omega)
          rwa [ite_eq_right n2]
        · contradiction

/-- A signed matrix implication together with a proof for the comparison
formula. The data supplies the comparison formula in full. -/
def proxy (t : ByteArray) (b : Block) (p : Nat) : Option Nat :=
  let sign := byte t p == 1
  let (a,r) := blockAt t 16 (p+1)
  if transferable (byte t r) t r a b sign then extra t a r else none

theorem proxy_ok : Correct S proxy := by
  intro t b p q h
  unfold proxy at h
  split at h
  next a r e =>
    dsimp only at h
    split at h
    · next ht => exact bridge_tape h ht
    · contradiction

end Rayo.Checker.Tape
