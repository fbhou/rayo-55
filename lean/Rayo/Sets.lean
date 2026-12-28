import Rayo.Enumerate

namespace Rayo
open Rayo55 Rayo55.Frame
universe u

/-- Images of a set under a function defined on its members. -/
class Images (S : Type u) [Frame S] where
  collect : (x : S) → ((a : S) → mem a x → S) → S
  spec (x : S) (f : (a : S) → mem a x → S) (b : S) :
    mem b (collect x f) ↔ ∃ a, ∃ ha : mem a x, b = f a ha

variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

theorem as_num {a : S} {n : Nat} (ha : a ∈ᵥ num n) : ∃ i, i < n ∧ a = num i := by
  induction n with
  | zero => exact (empty a ha).elim
  | succ n ih =>
    rcases ins.mp ha with h|h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i, by omega,e⟩

theorem eq_empty {a : S} (h : ∀ u, ¬u ∈ᵥ a) : a = zero :=
  Frame.ext _ _ fun u => iff_of_false (h u) (empty u)

theorem ne_iff_mem {a : S} : a ≠ zero ↔ ∃ u, u ∈ᵥ a := by
  exact ⟨fun ha => Classical.byContradiction fun h => ha (eq_empty fun u hu => h ⟨u,hu⟩),
    fun ⟨u,hu⟩ e => empty u (e ▸ hu)⟩

theorem ne_of_mem {a b : S} (h : a ∈ᵥ b) : a ≠ b := fun e => ir a (e.symm ▸ h)

theorem no_path {a : S} : ¬Relation.TransGen mem a a := by
  obtain ⟨y,rfl,H⟩ := minimal (fun t => t = a) a rfl
  exact fun h => H y h rfl

theorem path_ne {a b : S} (h : Relation.TransGen mem a b) : a ≠ b :=
  fun e => no_path (e ▸ h)

theorem no_three {a b c : S} (ab : a ∈ᵥ b) (bc : b ∈ᵥ c) (ca : c ∈ᵥ a) : False :=
  no_path (.tail (.tail (.single ab) bc) ca)

theorem no_four {a b c d : S} (ab : a ∈ᵥ b) (bc : b ∈ᵥ c)
    (cd : c ∈ᵥ d) (da : d ∈ᵥ a) : False :=
  no_path (.tail (.tail (.tail (.single ab) bc) cd) da)

def ofList : List S → S
  | [] => zero
  | x :: xs => add x (ofList xs)

@[simp] theorem mem_ofList {x : S} {xs : List S} : x ∈ᵥ ofList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [ofList, empty]
  | cons y ys ih => simp [ofList,insert_iff,ih]

theorem fresh (xs : List S) (P : S → Prop) :
    ∃ b : S, (∀ x ∈ xs, x ≠ b ∧ ¬b ∈ᵥ x ∧ (x ∈ᵥ b ↔ P x)) := by
  classical
  let d := ofList xs
  let b := add d (ofList (xs.filter (fun x => decide (P x))))
  have db : d ∈ᵥ b := (insert_iff _ _ _).mpr (.inl rfl)
  refine ⟨b,?_⟩
  intro x hx
  have xd : x ∈ᵥ d := mem_ofList.mpr hx
  refine ⟨path_ne (.tail (.single xd) db), fun bx => no_three xd db bx, ?_⟩
  simp [b, insert_iff, hx, ne_of_mem xd]

theorem fresh_above (xs : List S) : ∃ b : S, ∀ x ∈ xs, x ∈ᵥ b :=
  ⟨ofList xs,fun _ hx => mem_ofList.mpr hx⟩

variable [Images S]

def image (f : S → S) (x : S) : S := Images.collect x fun a _ => f a

@[simp] theorem in_image {f : S → S} {x b : S} :
    b ∈ᵥ image f x ↔ ∃ a, a ∈ᵥ x ∧ b = f a := by
  simp [image, Images.spec]

theorem image_congr (x : S) {f g : S → S}
    (h : ∀ a, a ∈ᵥ x → f a = g a) : image f x = image g x := by
  exact congrArg (Images.collect x) (funext fun a => funext (h a))

theorem image_id (x : S) : image id x = x := by
  apply Frame.ext
  intro a
  simp

theorem image_image (f g : S → S) (x : S) :
    image f (image g x) = image (f ∘ g) x := by
  apply Frame.ext
  intro a
  simp only [in_image,Function.comp_apply]
  constructor
  · rintro ⟨b,⟨c,hc,rfl⟩,rfl⟩
    exact ⟨c,hc,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_,⟨c,hc,rfl⟩,rfl⟩

theorem in_image_iff {f : S → S} (hi : ∀ ⦃x y⦄, f x = f y → x = y) {a b} :
    f a ∈ᵥ image f b ↔ a ∈ᵥ b := by
  constructor
  · rintro h
    obtain ⟨x,hx,e⟩ := in_image.mp h
    exact (hi e).symm ▸ hx
  · exact fun h => in_image.mpr ⟨_,h,rfl⟩

noncomputable def bump : S → S :=
  (Frame.founded (S := S)).fix fun x rec => add zero (Images.collect x rec)

theorem bump_eq (x : S) : bump x = add zero (image bump x) := by
  unfold bump
  rw [WellFounded.fix_eq]
  rfl

theorem mem_bump {a b : S} : a ∈ᵥ bump b ↔ a = zero ∨ ∃ c, c ∈ᵥ b ∧ a = bump c := by
  rw [bump_eq,insert_iff,in_image]

theorem bump_ne (x : S) : bump x ≠ zero :=
  ne_iff_mem.mpr ⟨_,mem_bump.mpr (.inl rfl)⟩

theorem bump_inj {x y : S} (h : bump x = bump y) : x = y := by
  induction x using (Frame.founded (S := S)).induction generalizing y with
  | h x ih =>
    apply Frame.ext
    intro t
    constructor
    · intro ht
      have hb : bump t ∈ᵥ bump y := h ▸ mem_bump.mpr (.inr ⟨t,ht,rfl⟩)
      obtain ⟨a,ha,e⟩ := (mem_bump.mp hb).resolve_left (bump_ne t)
      exact (ih t ht e).symm ▸ ha
    · intro ht
      have hb : bump t ∈ᵥ bump x := h.symm ▸ mem_bump.mpr (.inr ⟨t,ht,rfl⟩)
      obtain ⟨a,ha,e⟩ := (mem_bump.mp hb).resolve_left (bump_ne t)
      exact ih a ha e.symm ▸ ha

@[simp] theorem bump_mem {x y : S} : bump x ∈ᵥ bump y ↔ x ∈ᵥ y := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := (mem_bump.mp h).resolve_left (bump_ne x)
    exact (bump_inj e).symm ▸ ha
  · exact fun h => mem_bump.mpr (.inr ⟨x,h,rfl⟩)

theorem bump_num (n : Nat) : bump (num n : S) = num (n+1) := by
  induction n with
  | zero =>
    apply Frame.ext
    intro t
    rw [mem_bump]
    simp [num, succ, empty, insert_iff]
  | succ n ih =>
    change bump (succ (num n : S)) = succ (num (n+1))
    rw [← ih]
    apply Frame.ext
    intro t
    rw [mem_bump,ins,mem_bump]
    simp only [ins, or_and_right, exists_or, exists_eq_left, or_left_comm]

end Rayo
