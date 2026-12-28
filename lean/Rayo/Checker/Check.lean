import Rayo.Checker.Replay

namespace Rayo.Checker.Tape
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] [Images S] [Unions S]

/-- Refute each numeral from the starting point up to the cutoff,
followed by one proof with an arbitrary ordinal beyond the cutoff. -/
def range (t : ByteArray) (b : Block) : Nat → Nat → Nat → Option Nat
  | 0, k, p => prove t p b (World.tail k) (k+1) false
  | d+1, k, p =>
    (prove t p b (Basis.ordinals.world (k+1)) k false).bind (range t b d (k+1))

theorem range_ok {t b d k p q} (h : range t b d k p = some q) (hk : 2 ≤ k) :
    ∀ m, k ≤ m → ¬b.holds (num m : S) := by
  induction d generalizing k p with
  | zero =>
    intro m hm
    have v := refuted h (World.tail_ok S hk hm) (show k+1 < k+1+1 from Nat.lt_succ_self _)
    rwa [World.tail_value] at v
  | succ d ih =>
    rw [range] at h
    obtain ⟨u,hu,v⟩ := Option.bind_eq_some_iff.mp h
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl|lt
    · exact refuted hu (Basis.stable S .ordinals (by omega)) (Nat.lt_succ_self _)
    · exact ih v (by omega) _ lt

structure Sample where
  kind : Basis
  n : Nat
  i : Nat

def Sample.valid (s : Sample) := 2 ≤ s.n && s.i < s.n && s.n ≤ 16
def Sample.key (s : Sample) := s.kind.label s.i
def Sample.obj (s : Sample) : S := s.kind.value s.i
def Sample.check (s : Sample) (t : ByteArray) (b : Block) (p : Nat) :=
  prove t p b (s.kind.world s.n) s.i true

theorem Sample.ok {s : Sample} {t b p q} (hv : s.valid) (h : s.check t b p = some q) :
    b.holds (s.obj : S) := by
  simp only [Sample.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact proved h (Basis.stable S s.kind hv.1.1) hv.1.2

def two (t : ByteArray) (p : Nat) (b : Block) (s r : Sample) : Option Nat :=
  if s.valid && r.valid && s.key != r.key then
    (s.check t b p).bind (r.check t b)
  else none

theorem two_ok {t p b s r q} (h : two t p b s r = some q) : Avoids (S := S) b.holds := by
  unfold two at h
  split at h
  · next good =>
    simp only [Bool.and_eq_true,bne_iff_ne] at good
    obtain ⟨u,h1,h2⟩ := Option.bind_eq_some_iff.mp h
    intro n hn
    have e : (s.obj : S) = r.obj :=
      (hn.2 _ (Sample.ok good.1.1 h1)).trans (hn.2 _ (Sample.ok good.1.2 h2)).symm
    apply good.2
    simp only [Sample.valid,Bool.and_eq_true,decide_eq_true_eq] at good
    exact Basis.label_eq (by omega) (by omega) e
  · contradiction

def sample (t : ByteArray) (p : Nat) : Sample :=
  ⟨if byte t p == 0 then .ordinals else .hereditary,byte t (p+1),byte t (p+2)⟩

def dispatch (mode : Nat) (t : ByteArray) (b : Block) (p : Nat) : Option Nat :=
  if mode == 1 then prove t p b World.generic 2 false
  else if mode == 2 then prove t p b World.generic 2 true
  else if mode == 3 then range t b (byte t p) 2 (p+1)
  else if mode == 4 then two t (p+6) b (sample t p) (sample t (p+3))
  else none

def check (t : ByteArray) (b : Block) (p : Nat) : Option Nat :=
  dispatch (byte t p) t b (p+1)

theorem dispatch_ok {mode t b p q} (h : dispatch mode t b p = some q) :
    Avoids (S := S) b.holds := by
  unfold dispatch at h
  split at h
  · apply never
    intro n
    have hs := refuted h (World.generic_ok S n) (show 2 < 3 by decide)
    rwa [World.generic_value] at hs
  split at h
  · apply always
    intro n
    have hs := proved h (World.generic_ok S n) (show 2 < 3 by decide)
    rwa [World.generic_value] at hs
  split at h
  · exact never fun n => range_ok h (Nat.le_refl 2) (n+2) (by omega)
  split at h
  · exact two_ok h
  · contradiction

theorem sound (t : ByteArray) (b : Block) (p q : Nat) (h : check t b p = some q) :
    Avoids (S := S) b.holds := dispatch_ok h

end Rayo.Checker.Tape
