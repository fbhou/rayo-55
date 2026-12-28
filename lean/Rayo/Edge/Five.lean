import Rayo.Matrix

namespace Rayo.Edge.Five
open Rayo55 Rayo55.Frame Rayo.Checker Rayo.Diagram
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

/-- A four-point diagram and the four remaining pair relations. -/
structure Chart where
  base : Rayo.Diagram.Diagram
  tail : Pt → Link

def tails (a b c d : Link) (i : Pt) :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | _ => d

def extensions (x : Rayo.Diagram.Diagram) : List Chart :=
  links.flatMap fun a => links.flatMap fun b => links.flatMap fun c =>
    links.map fun d => ⟨x,tails a b c d⟩

def Chart.accept (z : Chart) :=
  pts.all fun i => pts.all fun j =>
    (z.tail i != .same || z.tail j == z.base j i) &&
    (z.base i j != .same || z.tail i == z.tail j) &&
    (z.tail i != .above || z.base i j != .inside ||
      (z.tail j != .inside && pts.all fun k => z.base j k != .inside ||
        (z.tail k != .inside && pts.all fun l => z.base k l != .inside || z.tail l != .inside)))

def charts := diagrams.flatMap fun d => (extensions d).filter Chart.accept
noncomputable def actual (v : Pt → S) (y : S) : Chart :=
  ⟨diagram v,fun i => link (v i) y⟩

theorem above_iff {x y : S} : link x y = .above ↔ y ∈ᵥ x := by
  rw [←link_inside,←link_rev]
  cases link y x <;> decide

theorem accept_actual (v : Pt → S) (y : S) : (actual v y).accept := by
  simp only [Chart.accept,actual,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq,Ne,diagram,link_same,link_inside,above_iff]
  intro i _ j _
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases e : v i = y
    · exact .inr (by rw [e])
    · exact .inl e
  · by_cases e : v i = v j
    · exact .inr (by rw [e])
    · exact .inl e
  · by_cases a : y ∈ᵥ v i
    · by_cases b : v i ∈ᵥ v j
      · right
        refine ⟨no_three a b,?_⟩
        intro k _
        by_cases c : v j ∈ᵥ v k
        · right
          refine ⟨no_four a b c,?_⟩
          intro l _
          by_cases d : v k ∈ᵥ v l
          · exact .inr fun e => no_path (.tail (.tail (.tail (.tail (.single a) b) c) d) e)
          · exact .inl d
        · exact .inl c
      · exact .inl (.inr b)
    · exact .inl (.inl a)

theorem in_charts (v : Pt → S) (y : S) : actual v y ∈ charts := by
  let f := fun i => link (v i) y
  refine List.mem_flatMap.mpr ⟨diagram v,List.mem_filter.mpr ⟨covered v,admits_ok v⟩,
    List.mem_filter.mpr ⟨?_,accept_actual _ _⟩⟩
  refine List.mem_flatMap.mpr ⟨f 0,link_mem _,List.mem_flatMap.mpr ⟨f 1,link_mem _,
    List.mem_flatMap.mpr ⟨f 2,link_mem _,List.mem_map.mpr ⟨f 3,link_mem _,?_⟩⟩⟩⟩
  apply congrArg (Chart.mk (diagram v))
  funext i
  revert i
  apply four <;> rfl

abbrev Point := Option Pt
def ps : List Point := none :: pts.map some
def Chart.edge (z : Chart) : Point → Point → Link
  | some i, some j => z.base i j
  | some i, none => z.tail i
  | none, some i => (z.tail i).rev
  | none, none => .same

def ptsAt (v : Pt → S) (y : S) : Point → S
  | none => y
  | some i => v i

theorem edge_actual (v : Pt → S) (y : S) (i j : Point) :
    (actual v y).edge i j = link (ptsAt v y i) (ptsAt v y j) := by
  cases i <;> cases j <;> first | rfl | exact link_rev _ _ | exact (link_self _).symm

def Chart.ordOK (z : Chart) : Bool :=
  let root := some (0 : Pt)
  ps.all fun i => z.edge i root != .inside || ps.all fun j =>
    (z.edge j i != .inside || z.edge j root == .inside) &&
    (z.edge j root != .inside || z.edge i j != .unrelated) &&
    (z.edge j i != .inside || ps.all fun k => z.edge k j != .inside || z.edge k i == .inside)

def Chart.emptyOK (z : Chart) := ps.all fun i => z.edge i (some 0) != .inside

theorem ord_actual (v : Pt → S) (y : S) (h : Ord (v 0)) : (actual v y).ordOK := by
  simp only [Chart.ordOK,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    edge_actual,Ne,link_inside]
  intro i _
  by_cases m : ptsAt v y i ∈ᵥ v 0
  · right
    intro j _
    refine ⟨⟨?_,?_⟩,?_⟩
    · by_cases z : ptsAt v y j ∈ᵥ ptsAt v y i
      · exact .inr (h.trans z m)
      · exact .inl z
    · by_cases mj : ptsAt v y j ∈ᵥ v 0
      · right
        by_cases e : ptsAt v y i = ptsAt v y j
        · rw [link_same.mpr e];decide
        by_cases z : ptsAt v y i ∈ᵥ ptsAt v y j
        · rw [link_inside.mpr z];decide
        have r := (h.of_mem m).compare (h.of_mem mj) e z
        rw [←link_rev,link_inside.mpr r];decide
      · exact .inl mj
    · by_cases e : ptsAt v y j ∈ᵥ ptsAt v y i
      · right
        intro k _
        by_cases a : ptsAt v y k ∈ᵥ ptsAt v y j
        · exact .inr ((h.of_mem m).trans a e)
        · exact .inl a
      · exact .inl e
  · exact .inl m

def rows (d : Domain) : List Chart :=
  match d with
  | .unrestricted => charts
  | .ordinal => charts.filter Chart.ordOK
  | .zero => charts.filter Chart.emptyOK

theorem occurs5 (v : Pt → S) (y : S) {d : Domain} (h : d.holds (v 0)) :
    actual v y ∈ rows d := by
  cases d with
  | unrestricted => exact in_charts _ _
  | ordinal => exact List.mem_filter.mpr ⟨in_charts _ _,ord_actual _ _ h⟩
  | zero =>
    refine List.mem_filter.mpr ⟨in_charts _ _,?_⟩
    simp only [Chart.emptyOK,List.all_eq_true,bne_iff_ne,Ne,edge_actual,link_inside]
    intro i _
    change ¬ptsAt v y i ∈ᵥ v 0
    change v 0 = zero at h
    rw [h]
    exact empty _

end Rayo.Edge.Five
