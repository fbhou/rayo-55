import Rayo.Checker.Universe

/-! One concrete interpretation of the set hypotheses.

A well-founded tree can have any family of children indexed by a type
in universe u. Quotient by extensional bisimulation. The resulting type
lives one universe higher. This construction requires no global choice
of an inaccessible cardinal in the object theory. -/
namespace Rayo.Iterative
open Rayo55
universe u

inductive Tree : Type (u+1) where
  | sup (I : Type u) (children : I → Tree)

namespace Tree

def rel : Tree.{u} → Tree.{u} → Prop
  | sup _ f, sup _ g =>
    (∀ i, ∃ j, rel (f i) (g j)) ∧ (∀ j, ∃ i, rel (f i) (g j))

theorem refl (x : Tree) : rel x x := by
  induction x with
  | sup I f ih => exact ⟨fun i => ⟨i,ih i⟩,fun i => ⟨i,ih i⟩⟩

theorem symm {x y : Tree} (e : rel x y) : rel y x := by
  induction x generalizing y with
  | sup I f ih =>
    cases y with | sup J g =>
    rw [rel] at e ⊢
    exact ⟨fun j => by obtain ⟨i,h⟩ := e.2 j; exact ⟨i,ih i h⟩,
           fun i => by obtain ⟨j,h⟩ := e.1 i; exact ⟨j,ih i h⟩⟩

theorem trans {x y z : Tree} (a : rel x y) (b : rel y z) : rel x z := by
  induction x generalizing y z with
  | sup I f ih =>
    cases y with | sup J g =>
    cases z with | sup K t =>
    rw [rel] at a b ⊢
    constructor
    · intro i
      obtain ⟨j,hij⟩ := a.1 i
      obtain ⟨k,hjk⟩ := b.1 j
      exact ⟨k,ih i hij hjk⟩
    · intro k
      obtain ⟨j,hjk⟩ := b.2 k
      obtain ⟨i,hij⟩ := a.2 j
      exact ⟨i,ih i hij hjk⟩

instance eqv : Setoid Tree.{u} := ⟨rel,⟨refl,fun h => symm h,fun a b => trans a b⟩⟩

def idx : Tree.{u} → Type u
  | sup I _ => I

def get : (x : Tree) → idx x → Tree
  | sup _ f => f

end Tree

def V : Type (u+1) := Quotient Tree.eqv.{u}

def mk (x : Tree.{u}) : V.{u} := Quotient.mk _ x

noncomputable def rep (x : V.{u}) : Tree.{u} := Classical.choose (Quotient.exists_rep x)
@[simp] theorem mk_rep (x : V) : mk (rep x) = x := Classical.choose_spec (Quotient.exists_rep x)

def children (t : Tree.{u}) (z : V.{u}) := ∃ i, z = mk (t.get i)

theorem eq_children {a b : Tree} (h : mk a = mk b) {z : V} :
    children a z ↔ children b z := by
  have e : Tree.rel a b := Quotient.exact h
  cases a with | sup I f =>
  cases b with | sup J g =>
  rw [Tree.rel] at e
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,u⟩ := e.1 i
    exact ⟨j,Quotient.sound u⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,u⟩ := e.2 j
    exact ⟨i,Quotient.sound (Tree.symm u)⟩

noncomputable def I (x : V.{u}) : Type u := (rep x).idx
noncomputable def atIndex (x : V) (i : I x) := mk ((rep x).get i)
noncomputable def member (y x : V) : Prop := children (rep x) y

theorem at_mem (x : V) (i : I x) : member (atIndex x i) x := ⟨i,rfl⟩

theorem as_member {x y : V} : member y x ↔ ∃ i, y = atIndex x i := Iff.rfl

theorem member_mk {t : Tree} {x : V} : member x (mk t) ↔ children t x :=
  eq_children (mk_rep _)

theorem ext (x y : V) (h : ∀ t, member t x ↔ member t y) : x = y := by
  rw [←mk_rep x,←mk_rep y]
  apply Quotient.sound
  change Tree.rel (rep x) (rep y)
  have e : ∀ t, children (rep x) t ↔ children (rep y) t := h
  generalize rep x = a at *
  generalize rep y = b at *
  cases a with | sup J f =>
  cases b with | sup K g =>
  rw [Tree.rel]
  constructor
  · intro j
    obtain ⟨i,he⟩ := (e (mk (f j))).mp ⟨j,rfl⟩
    exact ⟨i,Quotient.exact he⟩
  · intro i
    obtain ⟨j,he⟩ := (e (mk (g i))).mpr ⟨i,rfl⟩
    exact ⟨j,Quotient.exact he.symm⟩

theorem wf : WellFounded member.{u} := by
  apply WellFounded.intro
  intro x
  rw [←mk_rep x]
  generalize rep x = t
  induction t with
  | sup J f ih =>
    apply Acc.intro
    intro y hy
    obtain ⟨i,rfl⟩ := member_mk.mp hy
    exact ih i

noncomputable def pack {J : Type u} (f : J → V.{u}) : V.{u} :=
  mk (Tree.sup J fun i => rep (f i))

theorem pack_spec {J : Type u} {f : J → V.{u}} {x} : member x (pack f) ↔ ∃ i, x = f i := by
  rw [pack,member_mk]
  change (∃ i : J, x = mk (rep (f i))) ↔ _
  simp

noncomputable def zero : V.{u} := pack fun i : ULift.{u} Empty => nomatch i.down

noncomputable def insert (x y : V) : V :=
  pack (fun t : Option (I y) => match t with
    | none => x
    | some i => atIndex y i)

noncomputable def range (f : Nat → V.{u}) := pack fun n : ULift.{u} Nat => f n.down

noncomputable instance frame : Frame V.{u} where
  mem := member
  zero := zero
  add := insert
  range := range
  empty x := by
    intro e
    obtain ⟨i,_⟩ := pack_spec.mp e
    exact nomatch i.down
  insert_iff t x y := by
    rw [insert,pack_spec]
    constructor
    · rintro ⟨_|i,rfl⟩
      · exact .inl rfl
      · exact .inr (at_mem _ _)
    · rintro (rfl|h)
      · exact ⟨none,rfl⟩
      · obtain ⟨i,e⟩ := as_member.mp h
        exact ⟨some i,e⟩
  range_iff t f := by
    rw [range,pack_spec]
    exact ⟨fun ⟨i,h⟩ => ⟨i.down,h⟩,fun ⟨n,h⟩ => ⟨⟨n⟩,h⟩⟩
  ext := ext
  founded := wf

noncomputable instance images : Images V.{u} where
  collect x f := pack fun i : I x => f _ (at_mem x i)
  spec x f b := by
    change member b (pack fun i : I x => f _ (at_mem x i)) ↔ _
    rw [pack_spec]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,at_mem x i,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨i,e⟩ := as_member.mp ha
      subst a
      exact ⟨i,rfl⟩

noncomputable def union (x : V) :=
  pack fun z : (Σ i : I x, I (atIndex x i)) => atIndex (atIndex x z.1) z.2

noncomputable instance unions : Unions V.{u} where
  join := union
  spec x b := by
    change member x (union b) ↔ ∃ y, member y b ∧ member x y
    rw [union,pack_spec]
    constructor
    · rintro ⟨⟨i,j⟩,e⟩
      exact ⟨atIndex b i,at_mem _ _,⟨j,e⟩⟩
    · rintro ⟨y,hy,hx⟩
      obtain ⟨i,rfl⟩ := as_member.mp hy
      obtain ⟨j,rfl⟩ := as_member.mp hx
      exact ⟨⟨i,j⟩,rfl⟩

noncomputable def power (x : V) :=
  pack fun p : I x → Prop => pack fun i : {i // p i} => atIndex x i.val

theorem pow_iff (y x : V) :
    member y (power x) ↔ ∀ z, member z y → member z x := by
  rw [power,pack_spec]
  constructor
  · rintro ⟨p,rfl⟩ z h
    obtain ⟨i,e⟩ := pack_spec.mp h
    exact as_member.mpr ⟨i.val,e⟩
  · intro h
    refine ⟨fun i => member (atIndex x i) y,ext _ _ ?_⟩
    intro z
    rw [pack_spec]
    constructor
    · intro zy
      obtain ⟨i,e⟩ := as_member.mp (h z zy)
      subst z
      exact ⟨⟨i,zy⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact i.property

end Rayo.Iterative
