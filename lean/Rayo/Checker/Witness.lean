import Rayo.Checker.Extend

namespace Rayo.Checker.World
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] {w : World} {i : Nat}
local infix:50 " ∈ᵥ " => Frame.mem

def make (w : World) (m c : Mask) := w.grow.listing w.n m c

theorem make_ext [Unions S] {m c : Mask}
    (hm : subset m (low w.n)) (hc : subset c (low w.n)) : StableExt S w (w.make m c) := by
  apply one_step rfl
  intro ρ _
  let el := (indices m).map ρ
  let sets := (indices c).map ρ
  refine ⟨union (ofList el) (Unions.join (ofList sets)),?_⟩
  intro σ a e hs
  apply hs.grow.listing
  intro x
  rw [e,mem_union,mem_ofList,mem_join]
  simp only [el,sets,mem_ofList,List.mem_map,mem_indices]
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨z,⟨j,hj,rfl⟩,hz⟩)
    · exact .inl ⟨j,hj,a j (bit_low.mp (subset_iff.mp hm j hj))⟩
    · exact .inr ⟨j,hj,by rw [←a j (bit_low.mp (subset_iff.mp hc j hj))];exact hz⟩
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,hx⟩)
    · exact .inl ⟨j,hj,a j (bit_low.mp (subset_iff.mp hm j hj))⟩
    · exact .inr ⟨σ j,⟨j,hj,a j (bit_low.mp (subset_iff.mp hc j hj))⟩,hx⟩

/-- Choose a private marker after its predecessors have already been made.
No simultaneous choice of set ranks or pairwise inequivalence oracle. -/
def marker (w : World) : World :=
  let v := w.grow
  {v with tab := loop (fun t i => t.mark .path i w.n |>.mark .out w.n i |>.mark .out i w.n
    |>.link .diff w.n i) w.n v.tab}

theorem marker_ext (S : Type u) [Frame S] (w : World) : StableExt S w w.marker := by
  apply one_step rfl
  intro ρ _
  let a := ofList (names ρ w.n)
  refine ⟨sing a,?_⟩
  intro σ ag e h
  refine ⟨h.grow.1,?_⟩
  apply h.grow.2.loop
  intro t j ht hj
  have m : σ j ∈ᵥ a := by rw [←ag j hj];exact mem_ofList.mpr (named hj)
  have p : Relation.TransGen mem (σ j) (σ w.n) := by
    rw [e];exact .tail (.single m) (self_s _)
  apply Table.Ok.distinct _ (path_ne p).symm
  apply Table.Ok.mark
  · apply Table.Ok.mark
    · exact ht.mark p
    · exact fun h => no_path (.tail p h)
  · rw [e]
    exact fun u => ne_of_mem m (smem.mp u)

def minimum (w : World) (i : Nat) : World :=
  let v := w.grow
  {v with tab := (v.tab.mark .inside w.n i).link .apart w.n i}

theorem minimum_ext (hi : i < w.n) (h : w.tab.members w.n i ≠ 0) :
    StableExt S w (w.minimum i) := by
  apply one_step rfl
  intro ρ hv
  have m := (hv.2.members (has_log h)).2
  obtain ⟨x,hx,hd⟩ := min_disjoint m
  refine ⟨x,?_⟩
  intro σ a e hs
  refine ⟨hs.grow.1,?_⟩
  unfold minimum Table.link
  dsimp only
  apply Table.Ok.mark
  · apply Table.Ok.mark
    · apply hs.grow.2.mark
      rw [e,←a _ hi]
      exact hx
    · rw [e,←a _ hi]
      exact hd
  · rw [e,←a _ hi]
    exact fun t u v => hd t v u

def cap (w : World) : World :=
  let v := w.grow
  {v with tab := loop (fun t i => (t.mark .inside i w.n).mark .sub i w.n) w.n v.tab}

theorem cap_ext (S : Type u) [Frame S] [Unions S] (w : World) : StableExt S w w.cap := by
  apply one_step rfl
  intro ρ _
  obtain ⟨x,hx⟩ := upper (names ρ w.n)
  refine ⟨x,?_⟩
  intro σ a e hs
  refine ⟨hs.grow.1,?_⟩
  apply hs.grow.2.loop
  intro b j hb hj
  obtain ⟨m,s⟩ := hx _ (named hj)
  apply Table.Ok.mark
  · apply hb.mark
    rw [e,←a j hj]
    exact m
  · rw [e,←a j hj]
    exact s

def envelope (w : World) : World :=
  let v := w.grow
  {info := {v.info with limit := w.n},tab := v.tab.addMembers (low w.n) w.n}

theorem envelope_ext (S : Type u) [Frame S] [Images S] [Unions S] (w : World) :
    StableExt S w w.envelope := by
  apply one_step rfl
  intro ρ _
  obtain ⟨x,lim,hx⟩ := limit_exists (names ρ w.n)
  refine ⟨x,?_⟩
  intro σ a e hs
  have i := hs.grow.1
  refine ⟨⟨i.empty,i.unit,i.pred,?_,i.lists⟩,?_⟩
  · intro _
    change Limit (σ w.n)
    rwa [e]
  · apply hs.grow.2.addMembers
    intro j hj
    have lt := bit_low.mp hj
    rw [e,←a j lt]
    exact hx _ (named lt)

def below (w : World) : World :=
  let v := w.grow
  let t := v.tab.addMembers (w.tab.members w.n w.info.limit) w.n
  {v with tab := loop (fun b j => b.link .diff w.n j) w.n (t.mark .inside w.n w.info.limit)}

theorem below_ext (ne : w.info.limit ≠ 0) (lt : w.info.limit < w.n) :
    StableExt S w w.below := by
  apply one_step rfl
  intro ρ h
  obtain ⟨x,lim,hx⟩ := (h.1.limit ne).fresh (names ρ w.n)
  refine ⟨x,?_⟩
  intro σ a e hs
  refine ⟨hs.grow.1,?_⟩
  apply Table.Ok.loop
  · apply Table.Ok.mark
    · apply hs.grow.2.addMembers
      intro j hj
      obtain ⟨lj,mm⟩ := h.2.members hj
      rw [e,←a j lj]
      exact (hx _ (named lj)).2 mm
    · rw [e,←a _ lt];exact lim
  · intro b j hb hj
    apply hb.distinct
    rw [e,←a j hj]
    exact (hx _ (named hj)).1.symm

end Rayo.Checker.World
