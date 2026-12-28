import Rayo.Checker.World

/-! Soundness of finite saturation. A loss of information or a premature
fixed-point test can reject a valid proof but cannot validate a false one. -/
namespace Rayo.Checker.Table
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] {ρ : Env S} {t : Table} {i j : Nat} {w : Info}
local infix:50 " ∈ᵥ " => Frame.mem

def paths (t : Table) (i : Nat) : Table :=
  let u := t.put .path i (t.get .inside i)
  let v := eachBit (u.get .path i) u fun b j => b.put .path i (b.get .path j)
  eachBit (v.get .path i) (v.put .diff i (v.get .path i)) fun b j => b.mark .out j i

theorem Ok.paths (h : t.Ok ρ) (i : Nat) : (Table.paths t i).Ok ρ := by
  let u := t.put .path i (t.get .inside i)
  have hu : u.Ok ρ := h.put (fun _ e => Relation.TransGen.single (h.inside e))
  let v := eachBit (u.get .path i) u fun b j => b.put .path i (b.get .path j)
  have hv : v.Ok ρ := by
    apply hu.bits
    intro b j hb hj
    apply hb.put
    intro k hk
    exact (hu.path hj).trans (hb.path hk)
  unfold Table.paths
  apply Table.Ok.bits
  · exact hv.put (fun _ e => path_ne (hv.path e))
  · intro b j hb hj
    apply hb.mark
    intro m
    exact no_path (.tail (hv.path hj) m)

/-- All proper descendants of a finite ordinal belong to it. -/
def descend (w : Info) (t : Table) (i : Nat) : Table :=
  let a := t.get .path i &&& t.ords
  let b := if a != 0 then (t.mark .ord 0 i).put .inside i a else t
  if w.limit != 0 && t.atBit .path i w.limit then b.mark .inside i w.limit else b

theorem Ok.descend (h : t.Ok ρ) (hw : w.Ok ρ) (i : Nat) : (Table.descend w t i).Ok ρ := by
  unfold Table.descend
  dsimp only
  have v : ∀ j, has (t.get .path i &&& t.ords) j → ρ i ∈ᵥ ρ j := by
    intro j hj
    obtain ⟨p,o⟩ := bit_and.mp hj
    exact (h.ord o).trans.path (h.path p)
  apply Ok.guard
  · apply h.guard
    intro e
    obtain ⟨j,p,o⟩ := overlaps (bne_iff_ne.mp e)
    apply Ok.put _ v
    apply h.mark
    exact (h.ord o).of_mem (v j (bit_and.mpr ⟨p,o⟩))
  · intro e
    simp only [Bool.and_eq_true,bne_iff_ne] at e
    apply Ok.mark
    · apply h.guard
      intro g
      obtain ⟨j,p,o⟩ := overlaps (bne_iff_ne.mp g)
      apply Ok.put _ v
      apply h.mark
      exact (h.ord o).of_mem (v j (bit_and.mpr ⟨p,o⟩))
    · exact (hw.limit e.1).trans.path (h.path e.2)

def elementary (t : Table) (i j : Nat) : Table :=
  t.mark .out j i |>.mark .diff j i |>.link .diff j 0 |>.put .inside i (t.get .sub j)
    |>.put .out i (t.get .apart j) |>.put .diff j (t.get .out i)

theorem Ok.elementary (h : t.Ok ρ) (hz : ρ 0 = zero) (m : ρ i ∈ᵥ ρ j) :
    (t.elementary i j).Ok ρ := by
  have ne : ρ j ≠ ρ 0 := by rw [hz]; exact ne_iff_mem.mpr ⟨_,m⟩
  have ne' : ρ j ≠ ρ i := (ne_of_mem m).symm
  unfold Table.elementary
  apply Ok.put
  · apply Ok.put
    · apply Ok.put
      · apply Ok.distinct _ ne
        · apply Ok.mark
          · exact h.mark (cycle m)
          · exact ne'
      · exact fun _ e => h.sub e _ m
    · exact fun _ e => h.apart e _ m
  · exact fun k e eq => h.out e (eq ▸ m)

def propagate (n : Nat) (t : Table) (i : Nat) : Table :=
  let v := eachBit (t.get .inside i) t fun b j => b.elementary i j
  let x := eachBit (v.get .out i) v fun b j => b.put .diff j (b.get .inside i)
  let y := eachBit (x.get .sub i) x fun b j =>
    Checker.loop (fun c k => if c.atBit .out k j then c.mark .out k i else c) n b
  eachBit (y.get .diff i) y fun b j => b.mark .diff j i

theorem Ok.propagate (h : t.Ok ρ) (hz : ρ 0 = zero) (n i : Nat) :
    (Table.propagate n t i).Ok ρ := by
  let v := eachBit (t.get .inside i) t fun b j => b.elementary i j
  have hv : v.Ok ρ := by
    apply h.bits
    exact fun b _ hb hj => hb.elementary hz (h.inside hj)
  let x := eachBit (v.get .out i) v fun b j => b.put .diff j (b.get .inside i)
  have hx : x.Ok ρ := by
    apply hv.bits
    intro b j hb hj
    apply hb.put
    exact fun k hk e => hv.out hj (e.symm ▸ hb.inside hk)
  let y := eachBit (x.get .sub i) x fun b j =>
    Checker.loop (fun c k => if c.atBit .out k j then c.mark .out k i else c) n b
  have hy : y.Ok ρ := by
    apply hx.bits
    intro b j hb hj
    apply hb.loop
    intro c k hc _
    exact hc.guard (fun e => hc.mark (fun hi => hc.out e (hx.sub hj _ hi)))
  exact hy.bits (fun b _ hb hj => hb.mark (Ne.symm (hy.diff hj)))

def ordinalRules (w : Info) (t : Table) (i : Nat) : Table :=
  let a := if w.pred != 0 && t.atBit .inside i (w.pred+1) && t.atBit .diff i w.pred then
      t.mark .inside i w.pred else t
  if has t.ords i then
    let d := t.get .diff i
    let b := if has d 0 then a.mark .inside 0 i else a
    let c := if has d 0 && has d 1 then b.mark .inside 1 i else b
    c.addMembers (t.ords &&& d &&& t.get .out i) i
  else a

theorem Ok.ordinalRules (h : t.Ok ρ) (hw : w.Ok ρ) (i : Nat) :
    (Table.ordinalRules w t i).Ok ρ := by
  let a := if w.pred != 0 && t.atBit .inside i (w.pred+1) && t.atBit .diff i w.pred then
      t.mark .inside i w.pred else t
  have ha : a.Ok ρ := by
    apply h.guard
    intro e
    simp only [Bool.and_eq_true,bne_iff_ne] at e
    obtain ⟨m,hp,hq⟩ := hw.pred e.1.1
    apply h.mark
    have mt := h.inside e.1.2
    have ne := h.diff e.2
    rw [hq] at mt
    rw [hp] at ne ⊢
    exact (ins.mp mt).resolve_left ne
  by_cases ho : has t.ords i
  · have oi := h.ord ho
    let d := t.get .diff i
    have nz : has d 0 → ρ i ≠ zero := fun e => hw.empty ▸ h.diff e
    let b := if has d 0 then a.mark .inside 0 i else a
    have hb : b.Ok ρ := ha.guard fun e => ha.mark (hw.empty.symm ▸ oi.pos (nz e))
    let c := if has d 0 && has d 1 then b.mark .inside 1 i else b
    have hc : c.Ok ρ := by
      apply hb.guard
      intro e
      rw [Bool.and_eq_true] at e
      have ne : ρ i ≠ sing zero := hw.unit ▸ h.diff e.2
      apply hb.mark
      exact hw.unit.symm ▸ oi.more (nz e.1) ne
    unfold Table.ordinalRules
    simp only [ho,ite_true]
    apply hc.addMembers
    intro j hj
    simp only [bit_and] at hj
    exact oi.compare (h.ord hj.1.1) (h.diff hj.1.2) (h.out hj.2)
  · unfold Table.ordinalRules
    simp only [ite_eq_right ho]
    exact ha

def byListing (i : Nat) (t : Table) (l : Listing) : Table :=
  if subset l.covers (t.get .out i) && subset l.entries (t.get .diff i) then
    t.mark .out i l.name else t

theorem Ok.byListing (h : t.Ok ρ) {l : Listing} (hl : l.Ok ρ) (i : Nat) :
    (Table.byListing i t l).Ok ρ := by
  apply h.guard
  intro e
  rw [Bool.and_eq_true] at e
  apply h.mark
  intro m
  rcases hl _ m with ⟨j,hj,eq⟩|⟨j,hj,mm⟩
  · exact h.diff (subset_iff.mp e.2 j hj) eq
  · exact h.out (subset_iff.mp e.1 j hj) mm

theorem Ok.byListings (h : t.Ok ρ) {ls : List Listing} (hl : ∀ l ∈ ls, l.Ok ρ) (i : Nat) :
    (ls.foldl (Table.byListing i) t).Ok ρ := by
  induction ls generalizing t with
  | nil => exact h
  | cons l ls ih =>
    exact ih (h.byListing (hl l (by simp)) _) (fun b hb => hl b (by simp [hb]))

def row (w : Info) (t : Table) (i : Nat) : Table :=
  let a := descend w (t.paths i) i
  let b := (a.mark .out i i).mark .out i 0
  let c := ordinalRules w (propagate w.size b i) i
  w.lists.foldl (byListing i) c

theorem Ok.row (h : t.Ok ρ) (hw : w.Ok ρ) (i : Nat) : (Table.row w t i).Ok ρ := by
  have he : ¬ρ i ∈ᵥ ρ 0 := hw.empty.symm ▸ empty _
  unfold Table.row
  apply Ok.byListings _ hw.lists
  apply Ok.ordinalRules _ hw
  apply Ok.propagate _ hw.empty
  apply Ok.mark
  · apply Ok.mark
    · exact (h.paths i).descend hw i
    · exact ir _
  · exact he

def sweep (w : Info) (t : Table) :=
  loop (row w) w.size (loop (aliases w.size) w.size t)

theorem Ok.sweep (h : t.Ok ρ) (hw : w.Ok ρ) : (Table.sweep w t).Ok ρ := by
  unfold Table.sweep
  apply Ok.loop
  · exact h.loop (fun _ _ hv _ => hv.aliases _ _)
  · exact fun _ _ hv _ => hv.row hw _

def close (w : Info) : Nat → Table → Table
  | 0,t => t
  | k+1,t =>
    let v := sweep w t
    if v == t || v.clash w.size then v else close w k v

theorem Ok.close (h : t.Ok ρ) (hw : w.Ok ρ) (k : Nat) : (Table.close w k t).Ok ρ := by
  induction k generalizing t with
  | zero => exact h
  | succ k ih =>
    rw [Table.close]
    split
    · exact h.sweep hw
    · exact ih (h.sweep hw)

end Rayo.Checker.Table
