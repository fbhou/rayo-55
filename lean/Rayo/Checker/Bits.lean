import Rayo.Sets

/-! Finite sets of names encoded in natural numbers, without truncation. -/
namespace Rayo.Checker
abbrev Mask := Nat

@[inline] def one (i : Nat) : Mask := 2^i
@[inline] def low (n : Nat) : Mask := 2^n - 1
@[inline] def subset (a b : Mask) : Bool := a &&& b == a
@[inline] def has (a : Mask) (i : Nat) : Bool := a.testBit i

@[simp] theorem bit_one {i j : Nat} : has (one i) j ↔ i = j := by
  simp [has,one,Nat.testBit_two_pow]
@[simp] theorem bit_low {i n : Nat} : has (low n) i ↔ i < n := by
  simp [has,low,Nat.testBit_two_pow_sub_one]
@[simp] theorem bit_or {a b : Mask} {i : Nat} : has (a ||| b) i ↔ has a i ∨ has b i := by
  simp [has,Nat.testBit_or]
@[simp] theorem bit_and {a b : Mask} {i : Nat} : has (a &&& b) i ↔ has a i ∧ has b i := by
  simp [has,Nat.testBit_and]
@[simp] theorem bit_zero (i) : has 0 i = false := by simp [has]

theorem subset_iff {a b : Mask} : subset a b ↔ ∀ i, has a i → has b i := by
  simp only [subset,beq_iff_eq]
  constructor
  · intro e i hi
    exact (bit_and.mp (e.symm ▸ hi : has (a &&& b) i)).2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hh : has a i
    · exact by simp [show a.testBit i = true from hh,show b.testBit i = true from h i hh]
    · simp [show a.testBit i = false from Bool.eq_false_iff.mpr hh]

theorem has_log {m : Mask} (h : m ≠ 0) : has m m.log2 := Nat.testBit_log2 h

theorem overlaps {m n : Mask} (h : m &&& n ≠ 0) : ∃ i, has m i ∧ has n i :=
  ⟨_,bit_and.mp (has_log h)⟩

theorem index_bound {m i : Nat} (h : has m i) : i < m.log2+1 := by
  apply Nat.lt_of_not_ge
  intro e
  have v : m < 2^i := Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) e)
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow v).symm.trans h)

def indices (m : Mask) := (List.range (m.log2+1)).filter (has m)

@[simp] theorem mem_indices {m i : Nat} : i ∈ indices m ↔ has m i := by
  rw [indices,List.mem_filter,List.mem_range]
  exact ⟨And.right,fun h => ⟨index_bound h,h⟩⟩

/-- Tail-recursive descending iteration and its invariant. -/
@[specialize] def loop {α : Type} (f : α → Nat → α) : Nat → α → α
  | 0, a => a
  | k+1, a => loop f k (f a k)

theorem loop_inv {α : Type} {P : α → Prop} {f : α → Nat → α} {n : Nat} {a : α}
    (h : P a) (step : ∀ b i, P b → i < n → P (f b i)) : P (loop f n a) := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih =>
    exact ih (step a n h (by omega)) (fun b i hb hi => step b i hb (by omega))

@[specialize] def visitBits {α : Type} (f : α → Nat → α) : Nat → Mask → α → α
  | 0, _, a => a
  | k+1, m, a =>
    if m == 0 then a else
    let i := m.log2
    visitBits f k (m &&& low i) (f a i)

@[inline] def eachBit {α : Type} (m : Mask) (a : α) (f : α → Nat → α) : α :=
  visitBits f (m.log2+1) m a

theorem bits_inv {α : Type} {P : α → Prop} {f : α → Nat → α} {m : Mask} {a : α}
    (h : P a) (step : ∀ b i, P b → has m i → P (f b i)) : P (eachBit m a f) := by
  suffices go : ∀ n b u, P b → (∀ i, has u i → has m i) → P (visitBits f n u b) from
    go _ _ _ h fun _ z => z
  intro n
  induction n with
  | zero => exact fun _ _ z _ => z
  | succ n ih =>
    intro b u hb hu
    rw [visitBits]
    split
    · exact hb
    · next ne =>
      have hne : u ≠ 0 := fun e => ne (beq_iff_eq.mpr e)
      exact ih _ _ (step b u.log2 hb (hu _ (has_log hne))) fun i hi =>
        hu i (bit_and.mp hi).1

end Rayo.Checker
