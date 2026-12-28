import Rayo.Syntax

/-! An executable exhaustive reference enumerator and its exact specification.
    Later reductions may use smaller lists, but cannot change this specification. -/
namespace Rayo
open Rayo55 Rayo55.Frame
universe u

def atoms (n : Nat) : List Atom :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j => [⟨i,j,false⟩, ⟨i,j,true⟩]

@[simp] theorem mem_atoms {a : Atom} {n} : a ∈ atoms n ↔ a.within n := by
  rcases a with ⟨l,r,_|_⟩ <;> simp [atoms,Atom.within]

namespace Form

/-- Include all formulas of length *at most* b. We allow repetitions to keep
the partition of the two conjunction budgets particularly simple. -/
def gen (n : Nat) : Nat → Nat → List Form
  | 0, _ => []
  | d+1, b =>
    if b < 3 then [] else
      (atoms n).map atom ++
      (gen n d (b-3)).map neg ++
      (gen (n+1) d (b-4)).map ex ++
      (List.range (b-3+1)).flatMap fun i =>
        (gen n d i).flatMap fun l => (gen n d (b-3-i)).map (conj l)

theorem gen_iff {p : Form} {n b d} (hd : b ≤ d) :
    p ∈ gen n d b ↔ p.within n ∧ p.len ≤ b := by
  induction d generalizing n b p with
  | zero =>
    have := min_len p
    simp only [gen,List.not_mem_nil,false_iff,not_and]
    omega
  | succ d ih =>
    rw [gen]
    split
    · have := min_len p
      simp only [List.not_mem_nil,false_iff,not_and]
      omega
    · rename_i hb
      rw [List.mem_append, List.mem_append, List.mem_append,
          List.mem_map,List.mem_map,List.mem_map,List.mem_flatMap]
      constructor
      · rintro (((⟨a,ha,rfl⟩|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩)|⟨i,hi,h⟩)
        · exact ⟨mem_atoms.mp ha, Nat.le_of_not_gt hb⟩
        · obtain ⟨hw,hl⟩ := (ih (by omega) : t ∈ gen n d (b-3) ↔ _).mp ht
          exact ⟨hw, by simp only [len]; omega⟩
        · obtain ⟨hw,hl⟩ := (ih (by omega) : t ∈ gen (n+1) d (b-4) ↔ _).mp ht
          have := min_len t
          exact ⟨hw, by simp only [len]; omega⟩
        · have hlt := List.mem_range.mp hi
          obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp h
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
          obtain ⟨hw1,h1⟩ := (ih (by omega) : l ∈ gen n d i ↔ _).mp hl
          obtain ⟨hw2,h2⟩ := (ih (by omega) : t ∈ gen n d (b-3-i) ↔ _).mp ht
          exact ⟨⟨hw1,hw2⟩, by simp only [len]; omega⟩
      · rintro ⟨hw,hb'⟩
        cases p with
        | atom a => exact .inl (.inl (.inl ⟨a,mem_atoms.mpr hw,rfl⟩))
        | neg p =>
          simp only [len] at hb'
          exact .inl (.inl (.inr ⟨p,(ih (by omega)).mpr ⟨hw,by omega⟩,rfl⟩))
        | ex p =>
          simp only [len] at hb'
          exact .inl (.inr ⟨p,(ih (by omega)).mpr ⟨hw,by omega⟩,rfl⟩)
        | conj l t =>
          simp only [len] at hb'
          right
          refine ⟨l.len,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨l,?_,?_⟩⟩
          · exact (ih (by omega)).mpr ⟨hw.1, Nat.le_refl _⟩
          · exact List.mem_map.mpr ⟨t,(ih (by omega)).mpr ⟨hw.2, by omega⟩,rfl⟩

def enumerate (n b : Nat) : List Form := gen n b b

@[simp] theorem mem_enumerate {p : Form} {n b} :
    p ∈ enumerate n b ↔ p.within n ∧ p.len ≤ b := gen_iff (Nat.le_refl _)

end Form

variable {S : Type u} [Frame S]

theorem lower_iff_all (b : Nat) :
    Lower S b ↔ ∀ p ∈ Form.enumerate 1 b, Avoids (S := S) p.holds := by
  simp [Lower]

def checkAll (b : Nat) (test : Form → Bool) := (Form.enumerate 1 b).all test

theorem checkAll_sound {b} {test : Form → Bool}
    (sound : ∀ p, test p → Avoids (S := S) p.holds)
    (pass : checkAll b test) : Lower S b := by
  rw [lower_iff_all]
  exact fun p hp => sound p (List.all_eq_true.mp pass p hp)

theorem num_mem_iff {i j : Nat} : mem (num i : S) (num j) ↔ i < j := by
  suffices all : ∀ i j : Nat, i < j → mem (num i : S) (num j) by
    refine ⟨fun h => ?_,all i j⟩
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · exact lt
    · subst j; exact (ir _ h).elim
    · exact (cycle h (all _ _ gt)).elim
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro h
    by_cases e : i = j
    · subst j; exact step _
    · exact ins.mpr (.inr (ih (by omega)))

theorem num_inj {i j : Nat} (h : (num i : S) = num j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have m := (num_mem_iff (S := S)).mpr lt
    rw [h] at m
    exact (ir _ m).elim
  · exact eq
  · have m := (num_mem_iff (S := S)).mpr gt
    rw [h] at m
    exact (ir _ m).elim

theorem unique_index {P : S → Prop} {i j : Nat}
    (hi : UniqueAt P (num i)) (hj : UniqueAt P (num j)) : i = j :=
  num_inj (hj.2 _ hi.1)

def Bounds (S : Type u) [Frame S] (b m : Nat) := ∀ i, Named S b i → i < m

theorem exists_bound (S : Type u) [Frame S] (b : Nat) : ∃ m, Bounds S b m := by
  classical
  suffices h : ∀ l : List Form, ∃ m : Nat, ∀ p ∈ l, ∀ i, UniqueAt p.holds (num i : S) → i < m by
    obtain ⟨m,hm⟩ := h (Form.enumerate 1 b)
    exact ⟨m,fun i ⟨p,hw,hb,hu⟩ => hm p (Form.mem_enumerate.mpr ⟨hw,hb⟩) i hu⟩
  intro l
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨m,hm⟩ := ih
    by_cases h : ∃ i, UniqueAt a.holds (num i : S)
    · obtain ⟨i,hi⟩ := h
      refine ⟨m+i+1,fun p hp j hj => ?_⟩
      rcases List.mem_cons.mp hp with rfl|ht
      · have := unique_index hi hj
        omega
      · have := hm p ht j hj
        omega
    · refine ⟨m,fun p hp j hj => ?_⟩
      rcases List.mem_cons.mp hp with rfl|ht
      · exact (h ⟨j,hj⟩).elim
      · exact hm p ht j hj

theorem least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨i,hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases ht : ∃ j, j < i ∧ P j
    · obtain ⟨j,hj,hp⟩ := ht
      exact ih j hj hp
    · exact ⟨i,hi,fun m hm => Nat.le_of_not_gt fun hl => ht ⟨m,hl,hm⟩⟩

noncomputable def rayo (S : Type u) [Frame S] (b : Nat) : Nat :=
  Classical.choose (least (exists_bound S b))

theorem rayo_spec (S : Type u) [Frame S] (b) :
    Bounds S b (rayo S b) ∧ ∀ m, Bounds S b m → rayo S b ≤ m :=
  Classical.choose_spec (least (exists_bound S b))

theorem rayo_le_iff (S : Type u) [Frame S] (b m : Nat) :
    rayo S b ≤ m ↔ Bounds S b m :=
  ⟨fun h i hi => Nat.lt_of_lt_of_le ((rayo_spec S b).1 i hi) h, (rayo_spec S b).2 m⟩

theorem lower_iff_rayo_le (S : Type u) [Frame S] (b : Nat) :
    Lower S b ↔ rayo S b ≤ 2 := by
  rw [rayo_le_iff]
  constructor
  · rintro h i ⟨p,hw,hb,hu⟩
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i => exact (h p hw hb i hu).elim
  · exact fun h p hw hb n hu => by
      have := h (n+2) ⟨p,hw,hb,hu⟩
      omega

theorem upper55 (S : Type u) [Frame S] {b} (h : 55 ≤ b) : 3 ≤ rayo S b :=
  (rayo_spec S b).1 2 (two_named S h)

theorem threshold_of_lower (h : Lower S 54) (b : Nat) :
    3 ≤ rayo S b ↔ 55 ≤ b := by
  refine ⟨fun hb => ?_,upper55 S⟩
  apply Nat.le_of_not_gt
  intro ht
  have h' : Lower S b := fun p hw hl => h p hw (by omega)
  have := (lower_iff_rayo_le S b).mp h'
  omega

theorem plateau_of_lower (h : Lower S 54) {b : Nat} (lo : 30 ≤ b) (hi : b ≤ 54) :
    rayo S b = 2 := by
  have h' : Lower S b := fun p hw hl => h p hw (by omega)
  exact Nat.le_antisymm ((lower_iff_rayo_le S b).mp h') ((rayo_spec S b).1 1 (one_named S lo))
end Rayo
