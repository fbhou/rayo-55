import Rayo.Checker.Universe

namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

/-- A known path differs from a known membership. Only the latter may
be used to establish a positive atom. The ordinal mask uses row zero. -/
inductive Kind where
  | same | diff | inside | out | sub | apart | path | ord
  deriving DecidableEq, Repr

namespace Kind
@[inline] def code : Kind → Nat
  | same => 0 | diff => 1 | inside => 2 | out => 3
  | sub => 4 | apart => 5 | path => 6 | ord => 7

def means : Kind → S → S → Prop
  | same, x,y => x = y
  | diff, x,y => x ≠ y
  | inside, x,y => x ∈ᵥ y
  | out, x,y => ¬x ∈ᵥ y
  | sub, x,y => Contained x y
  | apart, x,y => Disjoint x y
  | path, x,y => Relation.TransGen mem x y
  | ord, _,y => Ord y

@[inline] def slot (t : Kind) (i : Nat) := 8*i + t.code

theorem slot_inj {t r : Kind} {i j : Nat} (h : t.slot i = r.slot j) :
    t = r ∧ i = j := by
  have a : t.code < 8 := by cases t <;> decide
  have b : r.code < 8 := by cases r <;> decide
  unfold slot at h
  have e : i = j := by omega
  have eq : t.code = r.code := by omega
  exact ⟨by cases t <;> cases r <;> first | rfl | contradiction, e⟩
end Kind

structure Table where
  cells : Array Mask
  deriving BEq

namespace Table

@[inline] def blank (capacity : Nat) : Table := ⟨Array.replicate (8*capacity) 0⟩
@[inline] def get (t : Table) (r : Kind) (i : Nat) : Mask :=
  t.cells[r.slot i]?.getD 0
@[inline] def atBit (t : Table) (r : Kind) (i j : Nat) := has (t.get r i) j
@[inline] def put (t : Table) (r : Kind) (i : Nat) (m : Mask) :=
  let prev := t.get r i
  let next := prev ||| m
  if prev == next then t else ⟨t.cells.setIfInBounds (r.slot i) next⟩
@[inline] def mark (t : Table) (r : Kind) (i j : Nat) := t.put r i (one j)
@[inline] def ords (t : Table) := t.get .ord 0

def Ok (t : Table) (ρ : Env S) : Prop :=
  ∀ (r : Kind) i j, t.atBit r i j → r.means (ρ i) (ρ j)

variable {ρ : Env S} {t : Table} {r : Kind} {i j m : Nat}

theorem blank_ok (cap : Nat) (ρ : Env S) : (blank cap).Ok ρ := by
  intro r i j h
  simp only [atBit,get,blank,Array.getElem?_replicate] at h
  split at h <;> simp at h

theorem Ok.put (h : t.Ok ρ) (v : ∀ j, has m j → r.means (ρ i) (ρ j)) :
    (t.put r i m).Ok ρ := by
  unfold Table.put
  dsimp only
  split
  · exact h
  · intro s u w he
    simp only [atBit,get,Array.getElem?_setIfInBounds] at he
    split at he
    · next eq =>
      obtain ⟨rfl,rfl⟩ := Kind.slot_inj eq
      split at he
      · exact (bit_or.mp he).elim (h _ _ _) (v w)
      · simp at he
    · exact h _ _ _ he

theorem Ok.mark (h : t.Ok ρ) (v : r.means (ρ i) (ρ j)) :
    (t.mark r i j).Ok ρ := by
  apply h.put
  intro u hu
  rwa [←bit_one.mp hu]

theorem Ok.same (h : t.Ok ρ) (e : t.atBit .same i j) : ρ i = ρ j := h _ _ _ e
theorem Ok.diff (h : t.Ok ρ) (e : t.atBit .diff i j) : ρ i ≠ ρ j := h _ _ _ e
theorem Ok.inside (h : t.Ok ρ) (e : t.atBit .inside i j) : ρ i ∈ᵥ ρ j := h _ _ _ e
theorem Ok.out (h : t.Ok ρ) (e : t.atBit .out i j) : ¬ ρ i ∈ᵥ ρ j := h _ _ _ e
theorem Ok.sub (h : t.Ok ρ) (e : t.atBit .sub i j) : Contained (ρ i) (ρ j) := h _ _ _ e
theorem Ok.apart (h : t.Ok ρ) (e : t.atBit .apart i j) : Disjoint (ρ i) (ρ j) := h _ _ _ e
theorem Ok.path (h : t.Ok ρ) (e : t.atBit .path i j) : Relation.TransGen mem (ρ i) (ρ j) := h _ _ _ e
theorem Ok.ord (h : t.Ok ρ) (e : has t.ords j) : Ord (ρ j) := h .ord 0 j e

def link (t : Table) (r : Kind) (i j : Nat) : Table := (t.mark r i j).mark r j i

theorem Ok.identify (h : t.Ok ρ) (e : ρ i = ρ j) : (t.link .same i j).Ok ρ :=
  (h.mark (r := .same) (i := i) (j := j) e).mark (r := .same) e.symm

theorem Ok.distinct (h : t.Ok ρ) (e : ρ i ≠ ρ j) : (t.link .diff i j).Ok ρ :=
  (h.mark (r := .diff) (i := i) (j := j) e).mark (r := .diff) (Ne.symm e)

@[inline] def addMembers (t : Table) (m : Mask) (i : Nat) :=
  eachBit m t fun q j => q.mark .inside j i

theorem Ok.addMembers (h : t.Ok ρ) (e : ∀ j, has m j → ρ j ∈ᵥ ρ i) :
    (t.addMembers m i).Ok ρ :=
  by
    unfold Table.addMembers
    apply bits_inv (P := fun s : Table => s.Ok ρ) h
    exact fun b j hb hj => hb.mark (e j hj)

def members (t : Table) (n i : Nat) :=
  loop (fun m j => if t.atBit .inside j i then m ||| one j else m) n 0

theorem Ok.members (h : t.Ok ρ) {n k : Nat} (e : has (t.members n i) k) :
    k < n ∧ ρ k ∈ᵥ ρ i := by
  have v : ∀ j, has (t.members n i) j → j < n ∧ ρ j ∈ᵥ ρ i := by
    apply loop_inv (P := fun m => ∀ j, has m j → j < n ∧ ρ j ∈ᵥ ρ i)
    · simp
    · intro b y hb hy j hj
      split at hj
      · next m =>
        rcases bit_or.mp hj with z|z
        · exact hb _ z
        · obtain rfl := bit_one.mp z
          exact ⟨hy,h.inside m⟩
      · exact hb _ hj
  exact v k e

def clashAt (t : Table) (i : Nat) : Bool :=
  (t.get .same i &&& t.get .diff i != 0) ||
  (t.get .inside i &&& t.get .out i != 0) ||
  t.atBit .path i i

def clash (t : Table) (n : Nat) := (List.range n).any t.clashAt

theorem Ok.no_clash (h : t.Ok ρ) (n : Nat) : ¬ t.clash n := by
  intro hc
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hc
  simp only [clashAt,Bool.or_eq_true,bne_iff_ne] at hi
  rcases hi with (v|v)|v
  · obtain ⟨j,l,r⟩ := overlaps v
    exact h.diff (i := i) (j := j) r (h.same l)
  · obtain ⟨j,l,r⟩ := overlaps v
    exact h.out (i := i) (j := j) r (h.inside l)
  · exact no_path (h.path v)

end Table
end Rayo.Checker
