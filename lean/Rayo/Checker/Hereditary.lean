import Rayo.Checker.Extend

namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u

theorem bit_lt {n i : Nat} (h : has n i) : i < n := by
  have hi : 2^i ≤ n := Nat.le_of_not_gt fun lt =>
    Bool.false_ne_true ((Nat.testBit_lt_two_pow lt).symm.trans h)
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self hi

variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

/-- Ackermann coding. This is used to provide particular alternative
solutions only. All quantifier domains remain the entire universe S. -/
def hf (n : Nat) : S :=
  ofList ((indices n).attach.map (fun i => hf i.val))
termination_by n
decreasing_by exact bit_lt (mem_indices.mp i.property)

theorem mem_hf {x : S} {n : Nat} : x ∈ᵥ hf n ↔ ∃ j, has n j ∧ x = hf j := by
  rw [hf,mem_ofList,List.mem_map]
  constructor
  · rintro ⟨⟨j,hj⟩,_,rfl⟩
    exact ⟨j,mem_indices.mp hj,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,mem_indices.mpr hj⟩,List.mem_attach _ _,rfl⟩

theorem hf_inj {i j : Nat} (h : (hf i : S) = hf j) : i = j := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hk
      have hm : (hf k : S) ∈ᵥ hf j := h ▸ mem_hf.mpr ⟨k,hk,rfl⟩
      obtain ⟨l,hl,e⟩ := mem_hf.mp hm
      exact (ih k (bit_lt hk) e).symm ▸ hl
    · intro hk
      have hm : (hf k : S) ∈ᵥ hf i := h.symm ▸ mem_hf.mpr ⟨k,hk,rfl⟩
      obtain ⟨l,hl,e⟩ := mem_hf.mp hm
      exact ih l (bit_lt hl) e.symm ▸ hl

theorem hf_mem_iff {i j : Nat} : (hf i : S) ∈ᵥ hf j ↔ has j i := by
  rw [mem_hf]
  exact ⟨fun ⟨k,h,e⟩ => (hf_inj e).symm ▸ h,fun h => ⟨_,h,rfl⟩⟩

@[simp] theorem hf_zero : (hf 0 : S) = zero := by
  apply eq_empty
  intro x
  simp [mem_hf]

theorem hf_power (n : Nat) : (hf (2^n) : S) = sing (hf n) := by
  apply Frame.ext
  intro x
  simp [mem_hf,has,Nat.testBit_two_pow,smem]

@[simp] theorem hf_one : (hf 1 : S) = sing zero := by
  simpa using hf_power (S := S) 0

@[simp] theorem hf_two : (hf 2 : S) = sing (sing zero) := by
  simpa using hf_power (S := S) 1

theorem hf_three : (hf 3 : S) = num 2 := by
  apply Frame.ext
  intro x
  rw [mem_hf]
  have mask (j) : has 3 j ↔ j = 0 ∨ j = 1 := by
    change has (low 2) j ↔ _
    rw [bit_low];omega
  simp [mask,num,succ,insert_iff,empty,sing,or_and_right,exists_or,or_comm]

theorem hf_eleven : (hf 11 : S) = num 3 := by
  apply Frame.ext
  intro x
  have mask (j) : has 11 j ↔ j = 3 ∨ has 3 j := by
    change has (one 3 ||| 3) j ↔ _
    rw [bit_or,bit_one,eq_comm]
  change x ∈ᵥ hf 11 ↔ x ∈ᵥ succ (num 2)
  rw [ins,← hf_three,mem_hf,mem_hf]
  simp [mask,or_and_right,exists_or]

def ordinalCode (n : Nat) :=
  match n with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 11
  | i+4 => 20+i

theorem small_code (i : Nat) (lt : i < 4) : (num i : S) = hf (ordinalCode i) := by
  match i with
  | 0 => exact hf_zero.symm
  | 1 => exact hf_one.symm
  | 2 => exact hf_three.symm
  | 3 => exact hf_eleven.symm
  | i+4 => omega

theorem compare_code {n i : Nat} (lt : i < 16) (e : (num n : S) = hf i) :
    ordinalCode n = i := by
  by_cases h : n < 4
  · exact hf_inj ((small_code _ h).symm.trans e)
  · have mem : (num 3 : S) ∈ᵥ num n := num_mem_iff.mpr (by omega)
    rw [e,← hf_eleven] at mem
    have b := hf_mem_iff.mp mem
    exact (Bool.false_ne_true ((Nat.testBit_lt_two_pow (show i < 2^11 by omega)).symm.trans b)).elim

theorem hf_ord {i : Nat} (e : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 11) : Ord (hf i : S) := by
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨0,hf_zero⟩
  · exact ⟨1,hf_one⟩
  · exact ⟨2,hf_three⟩
  · exact ⟨3,hf_eleven⟩

end Rayo.Checker
