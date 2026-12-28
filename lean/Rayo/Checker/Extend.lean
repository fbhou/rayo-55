import Rayo.Checker.Closure

namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

/-- Extend a valuation by a new slot. No freshness condition is imposed on
the value at the new slot unless the constructor justifies it. -/
def extend (ρ : Env S) (n : Nat) (x : S) : Env S := fun i => if i = n then x else ρ i

omit [Frame S] in
theorem extend_spec (ρ : Env S) (n : Nat) (x : S) : Agree n ρ (extend ρ n x) :=
  fun i hi => by simp [extend,show i ≠ n by omega]

omit [Frame S] in
theorem agree_extension {ρ τ : Env S} {n : Nat} {x : S}
    (h : Agree (n+1) (extend ρ n x) τ) : Agree n ρ τ ∧ τ n = x :=
  ⟨(extend_spec ρ n x).chain (h.weaken (by omega)),by simpa [extend] using (h n (by omega)).symm⟩

/-- Use exactly the earlier names. -/
def names (ρ : Env S) (n : Nat) := (List.range n).map ρ
omit [Frame S] in
theorem named {n i : Nat} {ρ : Env S} (h : i < n) : ρ i ∈ names ρ n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩

namespace World
variable {w v z : World} {ρ σ : Env S} {x : S} {i j : Nat}

abbrev n (w : World) := w.info.size
def StableExt (S : Type u) [Frame S] (w v : World) :=
  w.n ≤ v.n ∧ ∀ ρ : Env S, w.Stable ρ → ∃ σ, Agree w.n ρ σ ∧ v.Stable σ

theorem StableExt.refl (S : Type u) [Frame S] (w : World) : StableExt S w w :=
  ⟨Nat.le_refl _,fun ρ h => ⟨_,agree_refl _ ρ,h⟩⟩

theorem StableExt.trans (e : StableExt S w v) (f : StableExt S v z) : StableExt S w z := by
  refine ⟨Nat.le_trans e.1 f.1,?_⟩
  intro ρ h
  obtain ⟨σ,a,b⟩ := e.2 ρ h
  obtain ⟨τ,c,d⟩ := f.2 σ b
  exact ⟨τ,a.chain (c.weaken e.1),d⟩

def refresh (w : World) : World := {w with tab := Table.close w.info 16 w.tab}
def clash (w : World) := w.tab.clash w.n

theorem Ok.refresh (h : w.Ok ρ) : w.refresh.Ok ρ :=
  ⟨h.1,h.2.close h.1 _⟩

theorem Stable.refresh (h : w.Stable ρ) : w.refresh.Stable ρ := fun _ a => (h _ a).refresh

theorem Ok.no_clash (h : w.Ok ρ) : ¬w.clash := h.2.no_clash _

theorem refresh_ext (S : Type u) [Frame S] (w : World) : StableExt S w w.refresh :=
  ⟨Nat.le_refl _,fun ρ h => ⟨_,agree_refl _ ρ,h.refresh⟩⟩

def mark (w : World) (r : Kind) (i j : Nat) := {w with tab := w.tab.mark r i j}
def same (w : World) (i j : Nat) := {w with tab := w.tab.link .same i j}
def diff (w : World) (i j : Nat) := {w with tab := w.tab.link .diff i j}
def grow (w : World) : World := {info := {w.info with size := w.n+1},tab := w.tab.mark .same w.n w.n}

theorem Ok.mark {r : Kind} (h : w.Ok ρ) (e : r.means (ρ i) (ρ j)) :
    (w.mark r i j).Ok ρ := ⟨h.1,h.2.mark e⟩

theorem Ok.same (h : w.Ok ρ) (e : ρ i = ρ j) : (w.same i j).Ok ρ :=
  ⟨h.1,h.2.identify e⟩

theorem Ok.diff (h : w.Ok ρ) (e : ρ i ≠ ρ j) : (w.diff i j).Ok ρ :=
  ⟨h.1,h.2.distinct e⟩

theorem Ok.grow (h : w.Ok ρ) : w.grow.Ok ρ := by
  exact ⟨⟨h.1.empty,h.1.unit,h.1.pred,h.1.limit,h.1.lists⟩,h.2.mark rfl⟩

theorem Stable.grow_free (h : w.Stable ρ) (x : S) : w.grow.Stable (extend ρ w.n x) :=
  fun τ e => (h τ (agree_extension e).1).grow

theorem Stable.same (h : w.Stable ρ) (hi : i < w.n) (hj : j < w.n) (e : ρ i = ρ j) :
    (w.same i j).Stable ρ :=
  fun τ a => (h τ a).same ((a i hi).symm.trans (e.trans (a j hj)))

theorem Stable.diff (h : w.Stable ρ) (hi : i < w.n) (hj : j < w.n) (e : ρ i ≠ ρ j) :
    (w.diff i j).Stable ρ :=
  fun τ a => (h τ a).diff (by rwa [←a i hi,←a j hj])

theorem Stable.mark (h : w.Stable ρ) (hi : i < w.n) (hj : j < w.n) {r : Kind}
    (e : r.means (ρ i) (ρ j)) : (w.mark r i j).Stable ρ :=
  fun τ a => (h τ a).mark (by rwa [←a i hi,←a j hj])

def listing (w : World) (i : Nat) (entries covers : Mask) : World :=
  let tab := eachBit covers (w.tab.addMembers entries i) fun t j => t.mark .sub j i
  ⟨{w.info with lists := ⟨i,entries,covers⟩::w.info.lists},tab⟩

def defines (ρ : Env S) (i : Nat) (entries covers : Mask) :=
  ∀ x, x ∈ᵥ ρ i ↔ (∃ j, has entries j ∧ x = ρ j) ∨ (∃ j, has covers j ∧ x ∈ᵥ ρ j)

theorem Ok.listing {m c : Mask} (h : w.Ok ρ) (e : defines ρ i m c) :
    (w.listing i m c).Ok ρ := by
  refine ⟨⟨h.1.empty,h.1.unit,h.1.pred,h.1.limit,?_⟩,?_⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl|ht
    · exact fun x => (e x).mp
    · exact h.1.lists l ht
  · apply Table.Ok.bits
    · exact h.2.addMembers fun j hj => (e _).mpr (.inl ⟨j,hj,rfl⟩)
    · intro b j hb hj
      apply hb.mark
      exact fun x hx => (e x).mpr (.inr ⟨j,hj,hx⟩)

theorem defines_fixed {m c : Mask} {n : Nat} (e : defines ρ i m c)
    (a : Agree n ρ σ) (hi : i < n) (hm : subset m (low n)) (hc : subset c (low n)) :
    defines σ i m c := by
  intro x
  rw [←a i hi,e x]
  apply or_congr
  · exact exists_congr fun j => and_congr_right fun hj => by
      rw [a j (bit_low.mp (subset_iff.mp hm j hj))]
  · exact exists_congr fun j => and_congr_right fun hj => by
      rw [a j (bit_low.mp (subset_iff.mp hc j hj))]

theorem one_step (e : v.n = w.n+1)
    (build : ∀ ρ : Env S, w.Ok ρ → ∃ x : S, ∀ σ, Agree w.n ρ σ →
      σ w.n = x → w.Ok σ → v.Ok σ) : StableExt S w v := by
  refine ⟨by omega,?_⟩
  intro ρ h
  obtain ⟨x,hx⟩ := build ρ h.ok
  refine ⟨extend ρ w.n x,extend_spec _ _ _,?_⟩
  intro σ a
  change Agree v.n _ _ at a
  rw [e] at a
  obtain ⟨ag,m⟩ := agree_extension a
  exact hx σ ag m (h σ ag)

end World
end Rayo.Checker
