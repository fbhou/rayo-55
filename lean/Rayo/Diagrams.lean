import Rayo.Checker.Universe

/-! A four-place diagram is used for implications between quantifier-free
matrices. Only coverage of actual diagrams is needed. None of the three
quantifiers is restricted to the list of four places. -/
namespace Rayo.Diagram
open Rayo55 Rayo55.Frame Checker
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

inductive Link where
  | unrelated | same | inside | above
  deriving DecidableEq, Repr

def Link.rev : Link → Link
  | .inside => .above
  | .above => .inside
  | u => u

noncomputable def link (x y : S) : Link := by
  classical
  exact if x = y then .same else if x ∈ᵥ y then .inside else if y ∈ᵥ x then .above else .unrelated

@[simp] theorem link_same {x y : S} : link x y = .same ↔ x = y := by
  classical
  unfold link
  split
  · next e => simp [e]
  · next e => split <;> (try split) <;> simp [e]

@[simp] theorem link_inside {x y : S} : link x y = .inside ↔ x ∈ᵥ y := by
  classical
  unfold link
  by_cases e : x = y
  · simp [e,ir]
  · by_cases m : x ∈ᵥ y
    · simp [e,m]
    · by_cases n : y ∈ᵥ x <;> simp [e,m,n]

@[simp] theorem link_self (x : S) : link x x = .same := link_same.mpr rfl

theorem link_rev (x y : S) : (link x y).rev = link y x := by
  classical
  by_cases e : x = y
  · subst y;rw [link_self];rfl
  · by_cases m : x ∈ᵥ y
    · have n : ¬y ∈ᵥ x := cycle m
      simp [link,e,Ne.symm e,m,n,Link.rev]
    · by_cases n : y ∈ᵥ x <;> simp [link,e,Ne.symm e,m,n,Link.rev]

abbrev Pt := Fin 4
abbrev Diagram := Pt → Pt → Link
def pts : List Pt := [0,1,2,3]
def links : List Link := [.unrelated,.same,.inside,.above]

theorem four {P : Pt → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  rintro ⟨_|_|_|_|i,h⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

@[simp] theorem link_mem (v) : v ∈ links := by cases v <;> simp [links]
@[simp] theorem pt_mem (i) : i ∈ pts := by
  apply four <;> simp [pts]

def six (a b c d e f : Link) (i j : Pt) : Link :=
  match i.val,j.val with
  | 0,1 => a | 1,0 => a.rev
  | 0,2 => b | 2,0 => b.rev
  | 1,2 => c | 2,1 => c.rev
  | 0,3 => d | 3,0 => d.rev
  | 1,3 => e | 3,1 => e.rev
  | 2,3 => f | 3,2 => f.rev
  | _,_ => .same

def all : List Diagram :=
  links.flatMap fun a => links.flatMap fun b => links.flatMap fun c =>
    links.flatMap fun d => links.flatMap fun e => links.map (six a b c d e)

noncomputable def diagram (v : Pt → S) : Diagram := fun i j => link (v i) (v j)

theorem covered (v : Pt → S) : diagram v ∈ all := by
  let d := diagram v
  refine List.mem_flatMap.mpr ⟨d 0 1,link_mem _,List.mem_flatMap.mpr ⟨d 0 2,link_mem _,
    List.mem_flatMap.mpr ⟨d 1 2,link_mem _,List.mem_flatMap.mpr ⟨d 0 3,link_mem _,
    List.mem_flatMap.mpr ⟨d 1 3,link_mem _,List.mem_map.mpr ⟨d 2 3,link_mem _,?_⟩⟩⟩⟩⟩⟩
  funext i j
  revert i j
  apply four <;> apply four <;> first | rfl | exact link_rev _ _ | exact (link_self _).symm

def admits (d : Diagram) :=
  pts.all fun i => pts.all fun j => pts.all fun k =>
    (d i j != .same || d i k == d j k) &&
    (d i j != .inside || d j k != .inside ||
      (d k i != .inside && pts.all fun l => d k l != .inside || d l i != .inside))

theorem admits_ok (v : Pt → S) : admits (diagram v) := by
  simp only [admits,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    Ne,diagram,link_same,link_inside]
  intro i _ j _ k _
  constructor
  · by_cases e : v i = v j
    · exact .inr (by rw [e])
    · exact .inl e
  · by_cases a : v i ∈ᵥ v j
    · by_cases b : v j ∈ᵥ v k
      · right
        refine ⟨no_three a b,?_⟩
        intro l _
        by_cases c : v k ∈ᵥ v l
        · exact .inr (no_four a b c)
        · exact .inl c
      · exact .inl (.inr b)
    · exact .inl (.inl a)

def ordOK (d : Diagram) :=
  pts.all fun i => d i 0 != .inside || pts.all fun j =>
    (d j i != .inside || d j 0 == .inside) &&
    (d j 0 != .inside || d i j != .unrelated) &&
    (d j i != .inside || pts.all fun k => d k j != .inside || d k i == .inside)

theorem ordOK_ok (v : Pt → S) (h : Ord (v 0)) : ordOK (diagram v) := by
  simp only [ordOK,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    Ne,diagram,link_inside]
  intro i _
  by_cases m : v i ∈ᵥ v 0
  · right
    intro j _
    refine ⟨⟨?_,?_⟩,?_⟩
    · by_cases z : v j ∈ᵥ v i
      · exact .inr (h.trans z m)
      · exact .inl z
    · by_cases mj : v j ∈ᵥ v 0
      · right
        by_cases e : v i = v j
        · rw [link_same.mpr e];decide
        by_cases z : v i ∈ᵥ v j
        · rw [link_inside.mpr z];decide
        have r := (h.of_mem m).compare (h.of_mem mj) e z
        rw [←link_rev,link_inside.mpr r];decide
      · exact .inl mj
    · by_cases e : v j ∈ᵥ v i
      · right
        intro k _
        by_cases a : v k ∈ᵥ v j
        · exact .inr ((h.of_mem m).trans a e)
        · exact .inl a
      · exact .inl e
  · exact .inl m

def emptyOK (d : Diagram) := pts.all fun i => d i 0 != .inside

theorem emptyOK_ok (v : Pt → S) (h : v 0 = zero) : emptyOK (diagram v) := by
  simp [emptyOK,diagram,Ne,h,empty]

inductive Domain where
  | unrestricted | ordinal | zero
  deriving DecidableEq, Repr

def Domain.holds : Domain → S → Prop
  | .unrestricted,_ => True
  | .ordinal,x => Ord x
  | .zero,x => x = Frame.zero

def diagrams : List Diagram := all.filter admits
def ordered : List Diagram := diagrams.filter ordOK
def emptyCases : List Diagram := diagrams.filter emptyOK
def Domain.rows : Domain → List Diagram
  | .unrestricted => diagrams
  | .ordinal => ordered
  | .zero => emptyCases

theorem occurs (v : Pt → S) {u : Domain} (h : u.holds (v 0)) :
    diagram v ∈ u.rows := by
  have hj : diagram v ∈ diagrams := List.mem_filter.mpr ⟨covered v,admits_ok v⟩
  cases u with
  | unrestricted => exact hj
  | ordinal => exact List.mem_filter.mpr ⟨hj,ordOK_ok _ h⟩
  | zero => exact List.mem_filter.mpr ⟨hj,emptyOK_ok _ h⟩

end Rayo.Diagram
