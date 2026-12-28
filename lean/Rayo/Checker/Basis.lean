import Rayo.Checker.Hereditary
namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

inductive Basis where
  | ordinals
  | hereditary
  deriving BEq, Repr

namespace Basis
def value : Basis → Env S
  | .ordinals => num
  | .hereditary => hf

def label : Basis → Nat → Nat
  | .ordinals => ordinalCode
  | .hereditary => id

def members : Basis → Nat → Mask
  | .ordinals => low
  | .hereditary => id

def ordinal : Basis → Nat → Bool
  | .ordinals => fun _ => true
  | .hereditary => fun i => i == 0 || i == 1 || i == 3 || i == 11

def init (b : Basis) (n : Nat) (t : Table) (i : Nat) : Table :=
  let a := (t.mark .same i i).put .diff i (low n ^^^ one i)
  let v := a.addMembers (b.members i) i
  if b.ordinal i then v.mark .ord 0 i else v

def world (b : Basis) (n : Nat) : World :=
  ⟨{size := n, lists := (List.range n).map fun i => ⟨i,b.members i,0⟩},
   loop (b.init n) n (Table.blank 40)⟩

theorem value_inj {b : Basis} {i j : Nat} (h : (b.value i : S) = b.value j) : i = j := by
  cases b
  · exact num_inj h
  · exact hf_inj h

theorem label_eq {b c : Basis} {i j : Nat} (hi : i < 16) (hj : j < 16)
    (h : (b.value i : S) = c.value j) : b.label i = c.label j := by
  cases b <;> cases c
  · rw [num_inj (S := S) (i := i) (j := j) h]
  · exact compare_code hj h
  · exact (compare_code hi h.symm).symm
  · exact hf_inj h

theorem ord_ok {b : Basis} {i} (h : b.ordinal i) : Ord (b.value i : S) := by
  cases b
  · exact ⟨i,rfl⟩
  · apply hf_ord
    simpa [ordinal,or_assoc] using h

theorem member_lt {b : Basis} {i j} (h : has (b.members i) j) : j < i := by
  cases b
  · exact bit_low.mp h
  · exact bit_lt h

theorem spec (b : Basis) (x : S) (i : Nat) :
    x ∈ᵥ b.value i ↔ ∃ j, has (b.members i) j ∧ x = b.value j := by
  cases b
  · simp only [value,members,bit_low]
    exact ⟨as_num,fun ⟨j,hj,e⟩ => e.symm ▸ num_mem_iff.mpr hj⟩
  · exact mem_hf

theorem init_ok {n i : Nat} {b : Basis} {ρ : Env S} {t : Table}
    (a : Agree n b.value ρ) (hi : i < n) (h : t.Ok ρ) : (b.init n t i).Ok ρ := by
  have hv : ((t.mark .same i i).put .diff i (low n ^^^ one i)).Ok ρ := by
    apply Table.Ok.put
    · exact h.mark rfl
    · intro j hj
      have hj' : j < n ∧ i ≠ j := by
        simp only [has,low,one,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow] at hj
        by_cases e : i = j
        · subst j;simp [hi] at hj
        · simpa [e] using hj
      change ρ i ≠ ρ j
      rw [←a i hi,←a j hj'.1]
      exact fun e => hj'.2 (value_inj e)
  have hl : ∀ j, has (b.members i) j → ρ j ∈ᵥ ρ i := by
    intro j hj
    rw [←a i hi,b.spec]
    exact ⟨j,hj,(a j (Nat.lt_trans (member_lt hj) hi)).symm⟩
  apply (hv.addMembers hl).guard
  intro ho
  apply (hv.addMembers hl).mark
  change Ord (ρ i)
  rw [←a i hi]
  exact ord_ok ho

theorem stable (S : Type u) [Frame S] (b : Basis) {n} (hn : 2 ≤ n) :
    (b.world n).Stable (b.value : Env S) := by
  intro ρ a
  change Agree n b.value ρ at a
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [←a 0 (by omega)]
    cases b
    · rfl
    · exact hf_zero
  · rw [←a 1 (by omega)]
    cases b
    · rfl
    · exact hf_one
  · exact fun e => (e rfl).elim
  · exact fun e => (e rfl).elim
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    have lt := List.mem_range.mp hi
    intro x hx
    change x ∈ᵥ ρ i at hx
    rw [←a i lt,b.spec] at hx
    obtain ⟨j,hj,eq⟩ := hx
    exact .inl ⟨j,hj,eq.trans (a j (Nat.lt_trans (member_lt hj) lt))⟩
  · apply (Table.blank_ok 40 ρ).loop
    exact fun _ _ ht hi => init_ok a hi ht

end Basis

namespace World

def withTop (w : World) : World :=
  {w with tab := (w.tab.mark .ord 0 2).addMembers (low 2) 2}

theorem Ok.withTop {w : World} {ρ : Env S} (h : w.Ok ρ) (e : Ord (ρ 2))
    (hv : ∀ j, has (low 2) j → ρ j ∈ᵥ ρ 2) : w.withTop.Ok ρ := by
  refine ⟨h.1,?_⟩
  exact (h.2.mark (r := .ord) (i := 0) (j := 2) e).addMembers hv

/-- x is arbitrary subject to being a finite ordinal at least two. -/
def generic : World := (Basis.ordinals.world 2).grow.withTop

def genericEnv (m : Nat) : Env S := extend (fun i => num i) 2 (num (m+2))

theorem generic_value (m : Nat) : (genericEnv m 2 : S) = num (m+2) := rfl

theorem generic_ok (S : Type u) [Frame S] (m : Nat) :
    generic.Stable (genericEnv m : Env S) := by
  intro ρ a
  change Agree 3 (extend (Basis.ordinals.value : Env S) 2 (num (m+2))) ρ at a
  obtain ⟨ag,e⟩ := agree_extension (n := 2) a
  have h := Basis.stable S .ordinals (n := 2) (by decide) ρ ag
  have hv : ∀ j, has (low 2) j → ρ j ∈ᵥ ρ 2 := by
    intro j hj
    rw [e,←ag j (bit_low.mp hj)]
    exact num_mem_iff.mpr (by have := bit_low.mp hj;omega)
  exact h.grow.withTop ⟨m+2,e⟩ hv

def tail (k : Nat) : World :=
  let w := (Basis.ordinals.world k).grow.grow
  let t := (w.tab.mark .ord 0 k).mark .ord 0 (k+1)
  ⟨{w.info with pred := k},(t.addMembers (low (k-1)) k).addMembers (low (k+1)) (k+1)⟩

def tailEnv (k m : Nat) : Env S :=
  extend (extend num k (num (m-1))) (k+1) (num m)

theorem tail_value (k m : Nat) : (tailEnv k m (k+1) : S) = num m := by
  simp [tailEnv,extend]

theorem tail_ok (S : Type u) [Frame S] {k m : Nat} (hk : 2 ≤ k) (hkm : k ≤ m) :
    (tail k).Stable (tailEnv k m : Env S) := by
  intro ρ a
  change Agree (k+1+1) (tailEnv k m) ρ at a
  obtain ⟨ag,ex⟩ := agree_extension (n := k+1) a
  obtain ⟨ag',ep⟩ := agree_extension (n := k) ag
  have b := Basis.stable S .ordinals hk ρ ag'
  have h := b.grow.grow
  refine ⟨⟨h.1.empty,h.1.unit,?_,h.1.limit,h.1.lists⟩,?_⟩
  · intro _
    exact ⟨m-1,ep,show ρ (k+1) = num (m-1+1) from ex.trans (congrArg num (by omega))⟩
  · apply Table.Ok.addMembers
    · apply Table.Ok.addMembers
      · apply Table.Ok.mark
        · apply h.2.mark;exact ⟨_,ep⟩
        · exact ⟨_,ex⟩
      · intro i hi
        have := bit_low.mp hi
        rw [ep,←ag' i (by omega)]
        exact num_mem_iff.mpr (by omega)
    · intro i hi
      have := bit_low.mp hi
      rw [ex]
      by_cases e : i = k
      · rw [e,ep];exact num_mem_iff.mpr (by omega)
      · rw [←ag' i (by omega)]
        exact num_mem_iff.mpr (by omega)

end World
end Rayo.Checker
