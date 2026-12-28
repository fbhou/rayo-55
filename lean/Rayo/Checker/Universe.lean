import Rayo.Checker.Bits
namespace Rayo
open Rayo55 Rayo55.Frame
universe u

class Unions (S : Type u) [Frame S] where
  join : S → S
  spec (x b : S) : mem x (join b) ↔ ∃ y, mem y b ∧ mem x y

namespace Checker
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem
open Unions

def Contained (x y : S) := ∀ t, t ∈ᵥ x → t ∈ᵥ y
def Disjoint (x y : S) := ∀ t, t ∈ᵥ x → ¬t ∈ᵥ y
def Trans (x : S) := ∀ ⦃a b⦄, a ∈ᵥ b → b ∈ᵥ x → a ∈ᵥ x
def Ord (x : S) := ∃ n, x = num n
structure Limit (x : S) : Prop where
  trans : Trans x
  base : zero ∈ᵥ x
  close : ∀ y z, y ∈ᵥ x → z ∈ᵥ x → add y z ∈ᵥ x

theorem Trans.path {x y : S} (h : Trans y) (p : Relation.TransGen mem x y) : x ∈ᵥ y := by
  have aux {a b : S} (e : Relation.TransGen mem a b) (hb : b ∈ᵥ y) : a ∈ᵥ y := by
    induction e with
    | single g => exact h g hb
    | tail _ g ih => exact ih (h g hb)
  cases p with
  | single e => exact e
  | tail e g => exact aux e g

theorem Ord.trans {x : S} (h : Ord x) : Trans x := by
  obtain ⟨n,rfl⟩ := h
  exact fun _ _ => transitive n

theorem Ord.of_mem {x y : S} (h : Ord y) (e : x ∈ᵥ y) : Ord x := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨i,_,eq⟩ := as_num e
  exact ⟨i,eq⟩

theorem Ord.pos {x : S} (h : Ord x) (e : x ≠ zero) : zero ∈ᵥ x := by
  obtain ⟨_|n,rfl⟩ := h
  · exact (e rfl).elim
  · exact mem0 _

theorem Ord.more {x : S} (h : Ord x) (e : x ≠ zero) (ne : x ≠ sing zero) :
    sing zero ∈ᵥ x := by
  obtain ⟨n,rfl⟩ := h
  match n with
  | 0 => exact (e rfl).elim
  | 1 => exact (ne rfl).elim
  | _+2 => exact mem1 _

theorem Ord.compare {x y : S} (h : Ord x) (g : Ord y) (ne : x ≠ y)
    (ex : ¬ x ∈ᵥ y) : y ∈ᵥ x := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := g
  have eq : m ≠ n := fun e => ne (congrArg num e)
  rw [num_mem_iff] at ex ⊢
  omega

theorem Limit.in_list {x : S} (h : Limit x) (xs : List S) (m : ∀ y ∈ xs, y ∈ᵥ x) :
    ofList xs ∈ᵥ x := by
  induction xs with
  | nil => exact h.base
  | cons a xs ih => exact h.close _ _ (m a (by simp)) (ih fun y hy => m y (by simp [hy]))

theorem Limit.fresh {x : S} (h : Limit x) (xs : List S) :
    ∃ y, y ∈ᵥ x ∧ ∀ t ∈ xs, t ≠ y ∧ (t ∈ᵥ x → t ∈ᵥ y) := by
  classical
  let l := xs.filter (fun t => decide (t ∈ᵥ x))
  have hl : ∀ t ∈ l, t ∈ᵥ x := fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2
  have m := h.in_list l hl
  refine ⟨_,m,fun t ht => ?_⟩
  have hs : t ∈ᵥ x → t ∈ᵥ ofList l := fun u =>
    mem_ofList.mpr (List.mem_filter.mpr ⟨ht,decide_eq_true u⟩)
  exact ⟨fun e => ne_of_mem (hs (e.symm ▸ m)) e,hs⟩

theorem min_disjoint {x a : S} (ha : a ∈ᵥ x) : ∃ y, y ∈ᵥ x ∧ Disjoint y x := by
  obtain ⟨y,hy,h⟩ := minimal (fun u => u ∈ᵥ x) a ha
  exact ⟨y,hy,fun t ht => h t (.single ht)⟩

variable [Unions S]

def union (x y : S) := join (pair x y)
@[simp] theorem mem_join {x y : S} : x ∈ᵥ join y ↔ ∃ z, z ∈ᵥ y ∧ x ∈ᵥ z := spec _ _
@[simp] theorem mem_union {x y z : S} : x ∈ᵥ union y z ↔ x ∈ᵥ y ∨ x ∈ᵥ z := by
  simp [union,pmem,or_and_right,exists_or]

def cover (xs : List S) := union (ofList xs) (join (ofList xs))
theorem cover_iff {x : S} {xs : List S} :
    x ∈ᵥ cover xs ↔ x ∈ xs ∨ ∃ t ∈ xs, x ∈ᵥ t := by simp [cover]

theorem upper (xs : List S) : ∃ y, ∀ t ∈ xs, t ∈ᵥ y ∧ Contained t y :=
  ⟨cover xs,fun t ht => ⟨cover_iff.mpr (.inl ht),fun _ ha => cover_iff.mpr (.inr ⟨t,ht,ha⟩)⟩⟩

def hull (x : S) := join (orbit x join)

theorem hull_in {a x : S} (h : a ∈ᵥ x) : a ∈ᵥ hull x :=
  mem_join.mpr ⟨x,start_in x _,h⟩

theorem hull_trans (x : S) : Trans (hull x) := by
  intro a b ab bh
  obtain ⟨z,hz,hb⟩ := mem_join.mp bh
  exact mem_join.mpr ⟨join z,next_in hz,mem_join.mpr ⟨b,hb,ab⟩⟩

variable [Images S]

def closeOnce (x : S) :=
  union x (join (image (fun y => image (add y) x) x))

theorem close_iff {a x : S} :
    a ∈ᵥ closeOnce x ↔ a ∈ᵥ x ∨ ∃ y, y ∈ᵥ x ∧ ∃ z, z ∈ᵥ x ∧ a = add y z := by
  rw [closeOnce,mem_union,mem_join]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨y,hy,rfl⟩ := in_image.mp hu
    exact ⟨y,hy,in_image.mp h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨_,in_image.mpr ⟨y,hy,rfl⟩,in_image.mpr h⟩

theorem close_trans {x : S} (tx : Trans x) : Trans (closeOnce x) := by
  intro a b hab hb
  apply close_iff.mpr
  left
  rcases close_iff.mp hb with h|⟨y,hy,z,hz,rfl⟩
  · exact tx hab h
  · rcases (insert_iff _ _ _).mp hab with rfl|h
    · exact hy
    · exact tx h hz

theorem limit_exists (xs : List S) : ∃ y, Limit y ∧ ∀ t ∈ xs, t ∈ᵥ y := by
  let base := hull (ofList (zero::xs))
  let f := orbitSeq base closeOnce
  let y := join (orbit base closeOnce)
  have hy (x : S) : x ∈ᵥ y ↔ ∃ n, x ∈ᵥ f n := by
    simp [y,orbit,range_iff,f]
    constructor
    · rintro ⟨t,⟨i,rfl⟩,h⟩
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨_,⟨i,rfl⟩,h⟩
  have from_base (x : S) (h : x ∈ zero::xs) := (hy x).mpr ⟨0,hull_in (mem_ofList.mpr h)⟩
  have mono (x : S) (i j : Nat) (h : i ≤ j) (m : x ∈ᵥ f i) : x ∈ᵥ f j := by
    induction j with
    | zero =>
      have e : i = 0 := by omega
      exact e ▸ m
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le h with e|lt
      · exact e ▸ m
      · exact close_iff.mpr (.inl (ih (by omega)))
  refine ⟨y,⟨?_,from_base zero (by simp),?_⟩,fun t ht => from_base _ (by simp [ht])⟩
  · intro a b ab by'
    obtain ⟨n,hn⟩ := (hy b).mp by'
    have tf : ∀ i, Trans (f i) := by
      intro i
      induction i with
      | zero => exact hull_trans _
      | succ i ih => exact close_trans ih
    exact (hy _).mpr ⟨n,tf n ab hn⟩
  · intro u v hu hv
    obtain ⟨i,hi⟩ := (hy _).mp hu
    obtain ⟨j,hj⟩ := (hy _).mp hv
    exact (hy _).mpr ⟨i+j+1,close_iff.mpr (.inr
      ⟨_,mono u i (i+j) (by omega) hi,_,mono v j (i+j) (by omega) hj,rfl⟩)⟩

end Checker
end Rayo
