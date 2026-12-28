import Rayo.Visit
namespace Rayo
open Rayo55 Rayo55.Frame

def apt (k : Nat) (a : Atom) : Bool :=
  a.l != a.r && (!a.eq || (k ≤ a.l && a.l < a.r))

def pool (n k : Nat) := (atoms (k+n)).filter (apt k)

@[simp] theorem mem_pool {n k : Nat} {a : Atom} :
    a ∈ pool n k ↔ a.within (k+n) ∧ a.l ≠ a.r ∧
      (a.eq = false ∨ k ≤ a.l ∧ a.l < a.r) := by
  simp [pool,apt]

theorem range_pairwise (n : Nat) : (List.range n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  simpa

def earlier (a b : Atom) := a.key < b.key

theorem pool_order {n k : Nat} (bound : k+n ≤ 16) : (pool n k).Pairwise earlier := by
  apply List.Pairwise.filter
  rw [atoms,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      simp [earlier,Atom.key]
    · apply (range_pairwise _).imp
      intro j j' lt a ha b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [earlier,Atom.key] <;> omega
  · apply (range_pairwise _).imp
    intro i i' lt a ha b hb
    obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨j',hj',hb⟩ := List.mem_flatMap.mp hb
    have hjb := List.mem_range.mp hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [earlier,Atom.key] <;> omega

theorem ordered_sublist {as bs : List Atom}
    (ha : as.Pairwise earlier) (hb : bs.Pairwise earlier)
    (h : ∀ a ∈ as, a ∈ bs) : as.Sublist bs := by
  induction as generalizing bs with
  | nil => exact List.nil_sublist _
  | cons a as ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (h a (by simp))
    obtain ⟨hs,hp⟩ := List.pairwise_cons.mp ha
    obtain ⟨_,he,hc⟩ := List.pairwise_append.mp hb
    have hsub : as.Sublist r := by
      apply ih hp (List.pairwise_cons.mp he).2
      intro b hba
      have lt := hs b hba
      rcases List.mem_append.mp (h b (by simp [hba])) with hbl|hbr
      · exact (Nat.lt_asymm lt (hc b hbl a (by simp))).elim
      · rcases List.mem_cons.mp hbr with rfl|he
        · exact (Nat.lt_irrefl _ lt).elim
        · exact he
    exact (List.Sublist.cons_cons a hsub).trans (List.sublist_append_right _ _)

theorem key_inj {a b : Atom} {m : Nat} (ha : a.within m) (hb : b.within m) (hm : m ≤ 16)
    (e : a.key = b.key) : a = b := by
  rcases a with ⟨i,j,_|_⟩ <;> rcases b with ⟨u,v,_|_⟩ <;>
    simp [Atom.within,Atom.key] at ha hb e ⊢ <;> omega

namespace Block
universe u
variable {S : Type u} [Frame S] {C : Env S → Prop} {n k : Nat} {as : List Atom} {cs : List Block}

theorem Tight.pooled (h : Tight n C (.mk k as cs)) (bound : k+n ≤ 16) :
    as.Sublist (pool n k) := by
  have hv := h.valid
  rw [scope] at hv
  apply ordered_sublist _ (pool_order bound)
  · intro a ha
    apply mem_pool.mpr
    refine ⟨hv.1 a ha,h.no_self ha,?_⟩
    cases e : a.eq
    · exact .inl rfl
    · exact .inr (h.eq_ok ha e)
  · suffices HH : ∀ l r : List Atom, as = l++r → r.Pairwise earlier from HH [] as rfl
    intro l r
    induction r generalizing l with
    | nil => simp
    | cons a r ih =>
      intro eq
      rw [List.pairwise_cons]
      have tail := ih (l++[a]) (by simpa)
      refine ⟨?_,tail⟩
      intro b hb
      obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hb
      subst as
      have hc : Tight n C (.mk k (l++a::u++b::v) cs) := by simpa using h
      have le := hc.ordered
      have ne : a ≠ b := by
        intro e
        subst b
        exact h.no_repeat (by simp)
      have ha := hv.1 a (by simp)
      have hb' := hv.1 b (by simp)
      exact Nat.lt_of_le_of_ne le (fun e => ne (key_inj ha hb' bound e))

end Block
end Rayo
