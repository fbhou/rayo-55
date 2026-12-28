import Rayo.Levels
namespace Rayo.Block
open Rayo55 Rayo55.Frame
universe u

def endpoints (as : List Atom) := as.flatMap fun a => [a.l,a.r]
def lowerSlots (k : Nat) (xs : List Nat) := (xs.filter (k ≤ ·)).map (· - k)
def free : Block → List Nat
  | mk k as cs => lowerSlots k (endpoints as ++ cs.flatMap free)

@[simp] theorem lower_mem {i k : Nat} {xs : List Nat} :
    i ∈ lowerSlots k xs ↔ i+k ∈ xs := by
  simp only [lowerSlots,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨j,⟨hj,hk⟩,rfl⟩
    rwa [Nat.sub_add_cancel hk]
  · exact fun h => ⟨i+k,⟨h,by omega⟩,by omega⟩

theorem endpoints_length (as : List Atom) : (endpoints as).length = 2 * as.length := by
  unfold endpoints
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil];omega

theorem scan_free {b : Block} {p : Bool} {d i : Nat} {e : Event}
    (he : e ∈ b.scan d p) (ht : touches i e) : i+d ∈ b.free := by
  induction b using treeInd generalizing d p with
  | node k as cs ih =>
    rw [free,lower_mem,show i+d+k = i+(k+d) by omega]
    rw [scan] at he
    rcases List.mem_append.mp he with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      apply List.mem_append.mpr
      left
      exact List.mem_flatMap.mpr ⟨a,ha,by simpa [touches,eq_comm] using ht⟩
    · obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp h
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c,hc,ih c hc h⟩))

theorem event_free {as cs i e} (he : e ∈ events as cs) (ht : touches i e) :
    i ∈ endpoints as ++ cs.flatMap free := by
  rcases List.mem_append.mp he with h|h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨a,ha,by simpa [touches,eq_comm] using ht⟩))
  · obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp h
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c,hc,scan_free h ht⟩))

theorem reduce_length {k : Nat} {xs : List Nat} (h : k ∈ xs) :
    (xs.filter (k+1 ≤ ·)).length < (xs.filter (k ≤ ·)).length := by
  have le (ys : List Nat) : (ys.filter (k+1 ≤ ·)).length ≤ (ys.filter (k ≤ ·)).length := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y ys ih =>
      simp only [List.filter_cons,decide_eq_true_eq]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  have := le l
  have := le r
  simp only [List.filter_append,List.filter_cons,decide_eq_true_eq,List.length_append,
    show ¬k+1 ≤ k by omega,Nat.le_refl,ite_true,ite_false,List.length_cons]
  omega

theorem enough_slots {xs : List Nat} {k : Nat} (h : ∀ i, i < k → i ∈ xs) :
    k + (lowerSlots k xs).length ≤ xs.length := by
  simp only [lowerSlots,List.length_map]
  induction k with
  | zero => rw [Nat.zero_add];exact List.length_filter_le _ _
  | succ k ih =>
    have l := ih (fun i hi => h i (by omega))
    have r := reduce_length (h k (by omega))
    omega

variable {S : Type u} [Frame S] {C : Env S → Prop} {n : Nat} {b : Block}

theorem Tight.slots (h : Tight n C b) : b.quant + b.free.length ≤ 2*b.leaves := by
  induction b using treeInd generalizing n C with
  | node k as cs ih =>
    have u : ∀ i, i < k → i ∈ endpoints as ++ cs.flatMap free := by
      intro i hi
      obtain ⟨e,he,ht⟩ := h.used hi
      exact event_free he ht
    have t : ∀ c ∈ cs, c.quant + c.free.length ≤ 2*c.leaves :=
      fun c hc => ih c hc (h.child hc)
    have bound : (cs.map quant).sum + (cs.flatMap free).length ≤ 2 * (cs.map leaves).sum := by
      clear h ih u
      induction cs with
      | nil => exact Nat.le_refl _
      | cons c cs ic =>
        have := t c (by simp)
        have := ic (fun d hd => t d (by simp [hd]))
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
        omega
    have slots := enough_slots u
    rw [List.length_append,endpoints_length] at slots
    rw [quant,free,leaves]
    omega

variable [Images S]

theorem Root.counts (h : Root S b) : 3 ≤ b.quant ∧ b.quant+1 ≤ 2*b.leaves ∧ 1 ≤ b.negs := by
  have f : 0 ∈ b.free := by
    apply Classical.byContradiction
    intro hn
    exact h.2.2 (monotone_avoids (p := true) h.2.1
      (fun e he ht => (hn (scan_free he ht)).elim))
  have fl := List.length_pos_of_mem f
  have sl := h.1.slots
  have q : ¬b.quant ≤ 2 := fun u => h.2.2 (few u)
  have r : b.negs ≠ 0 := fun e => h.2.2 (pure_avoids (no_neg e))
  omega

theorem Root.budget (h : Root S b) (hw : b.weight ≤ 57) :
    3 ≤ b.quant ∧ b.quant ≤ 7 ∧ 2 ≤ b.leaves ∧ b.leaves ≤ 7 ∧
    1 ≤ b.negs ∧ b.negs ≤ 11 ∧ b.quant + 1 ≤ 2*b.leaves ∧
    4*b.quant + 6*b.leaves + 3*b.negs ≤ 57 := by
  rw [cost] at hw
  obtain ⟨_,_,_⟩ := h.counts
  omega

end Rayo.Block
