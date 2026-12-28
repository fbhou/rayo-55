import Rayo.Pool

namespace Rayo
open Rayo55 Rayo55.Frame
inductive Shape where
  | node (vars count : Nat) (kids : List Shape)
  deriving Repr

def Block.shape : Block → Shape
  | .mk k as cs => .node k as.length (cs.map Block.shape)

namespace Shape
/-- n is the incoming context length. q, a, r are the total numbers
of variables, atoms, and negation blocks to distribute. -/
abbrev Forests := Nat → Nat → Nat → Nat → List (List Shape)

def grow (fs : Forests) (top : Bool) (n q a r : Nat) : List Shape :=
  (List.range (q+1)).flatMap fun k =>
    let slots := (pool n k).length
    (List.range (min slots a + 1)).flatMap fun v =>
      if v == 0 && r == 0 then [] else
      if v == a && r != 0 then [] else
      (fs (k+n) (q-k) (a-v) r).filterMap fun cs =>
        if !top && k == 0 && v == 0 && cs.length == 1 then none else some (node k v cs)

def forests : Nat → Forests
  | 0 => fun _ q a r => if q == 0 && a == 0 && r == 0 then [[]] else []
  | d+1 => fun n q a r =>
    if r == 0 then (if q == 0 && a == 0 then [[]] else []) else
    (List.range r).flatMap fun s =>
      let nr := r-1-s
      (List.range (q+1)).flatMap fun i =>
        if nr == 0 && i != q then [] else
        (List.range a).flatMap fun j =>
          if (nr == 0) != (j+1 == a) then [] else
          let trees := grow (forests d) false n i (j+1) s
          let rest := forests d n (q-i) (a-(j+1)) nr
          trees.flatMap fun t => rest.map (t :: ·)

def all (q a r : Nat) := grow (forests r) true 1 q a r

def headers : List (Nat × Nat × Nat) :=
  (List.range 8).flatMap fun q =>
    (List.range 8).flatMap fun a =>
      (List.range 12).filterMap fun r =>
        if 3 ≤ q && q+1 ≤ 2*a && 1 ≤ r && 4*q+6*a+3*r ≤ 57 then some (q,a,r) else none

def schedule : List Shape := headers.flatMap fun ⟨q,a,r⟩ => all q a r

universe u
variable {S : Type u} [Frame S]
open Block
def totalQ (cs : List Block) := (cs.map Block.quant).sum
def totalA (cs : List Block) := (cs.map Block.leaves).sum
def totalR (cs : List Block) := (cs.map fun c => c.negs+1).sum

def Admitted (S : Type u) [Frame S] (n : Nat) (cs : List Block) :=
  ∀ c ∈ cs, (∃ C : Env S → Prop, Tight n C c) ∧ ∀ b, c ≠ .mk 0 [] [b]

theorem admit_kids {n k as cs} {C : Env S → Prop} (h : Tight n C (.mk k as cs)) :
    Admitted S (k+n) cs := by
  intro c hc
  refine ⟨⟨_,h.child hc⟩,?_⟩
  rintro b rfl
  exact h.no_double hc

theorem positive {b : Block} {n} {C : Env S → Prop} (h : Tight n C b) : 0 < b.leaves := by
  induction b using treeInd generalizing n C with
  | node k as cs ih =>
    have e := h.not_empty
    rw [leaves]
    cases cs with
    | nil => simp at e;omega
    | cons c cs =>
      have := ih c (by simp) (h.child (by simp))
      rw [List.map_cons,List.sum_cons]
      omega

theorem nonempty_iff {cs : List Block} {n} (h : Admitted S n cs) :
    (totalR cs = 0 ↔ cs = []) ∧ (totalA cs = 0 ↔ cs = []) := by
  cases cs with
  | nil => simp [totalR,totalA]
  | cons c cs =>
    obtain ⟨C,hc⟩ := (h c (by simp)).1
    have := positive hc
    simp only [totalR,totalA,List.map_cons,List.sum_cons,List.cons_ne_nil,iff_false]
    omega

theorem grow_mem {n k : Nat} {as : List Atom} {cs : List Block} {top : Bool} {fs : Forests}
    {C : Env S → Prop} (h : Tight n C (.mk k as cs))
    (bound : k+n ≤ 16) (valid : top = false → ∀ b, Block.mk k as cs ≠ Block.mk 0 [] [b])
    (kids : cs.map Block.shape ∈ fs (k+n) (totalQ cs) (totalA cs) (totalR cs)) :
    (Block.mk k as cs).shape ∈ grow fs top n (Block.mk k as cs).quant (Block.mk k as cs).leaves
      (Block.mk k as cs).negs := by
  rw [grow,quant,leaves,negs,Block.shape]
  change Shape.node k as.length _ ∈ _
  have slot := (h.pooled bound).length_le
  refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨as.length,List.mem_range.mpr (by omega),?_⟩
  have ht := nonempty_iff (admit_kids h)
  have hp := h.not_empty
  change _ ∈ (if as.length == 0 && totalR cs == 0 then [] else
    if as.length == as.length + totalA cs && totalR cs != 0 then [] else
    (fs (k+n) (k+totalQ cs-k) (as.length+totalA cs-as.length) (totalR cs)).filterMap _)
  have hn : ¬(as.length = 0 ∧ totalR cs = 0) := by
    rintro ⟨hz,hr⟩
    rw [ht.1.mp hr] at hp
    simp [hz] at hp
  have hm : ¬(as.length = as.length + totalA cs ∧ totalR cs ≠ 0) := by
    rintro ⟨he,hr⟩
    exact hr (ht.1.mpr (ht.2.mp (by omega)))
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,hn,hm,ite_false,Nat.add_sub_cancel_left]
  refine List.mem_filterMap.mpr ⟨_,kids,?_⟩
  simp only [Bool.not_eq_true',List.length_map]
  split
  · next bad =>
    obtain ⟨⟨⟨htop,rfl⟩,e⟩,hcs⟩ := bad
    have ha := List.eq_nil_of_length_eq_zero e
    obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp hcs
    exact (valid htop c (by rw [ha,hc])).elim
  · rfl

theorem forests_mem {n cs} (d : Nat) (ha : Admitted S n cs)
    (bound : n + totalQ cs ≤ 16) (fuel : totalR cs ≤ d) :
    cs.map Block.shape ∈ forests d n (totalQ cs) (totalA cs) (totalR cs) := by
  induction d generalizing n cs with
  | zero =>
    have e := (nonempty_iff ha).1.mp (by omega)
    subst cs
    simp [forests,totalQ,totalA,totalR]
  | succ d ih =>
    cases cs with
    | nil => simp [forests,totalQ,totalA,totalR]
    | cons c cs =>
      obtain ⟨⟨C,hc⟩,valid⟩ := ha c (by simp)
      have rest : Admitted S n cs := fun x hx => ha x (by simp [hx])
      have pos := positive hc
      have den := nonempty_iff rest
      rw [List.map_cons,forests]
      have eq : totalQ (c::cs) = c.quant + totalQ cs := by simp [totalQ]
      have ea : totalA (c::cs) = c.leaves + totalA cs := by simp [totalA]
      have er : totalR (c::cs) = c.negs + 1 + totalR cs := by simp [totalR]
      rw [eq] at bound
      rw [er] at fuel
      rw [eq,ea,er]
      simp only [beq_iff_eq,show ¬c.negs+1+totalR cs=0 by omega,ite_false]
      refine List.mem_flatMap.mpr ⟨c.negs,List.mem_range.mpr (by omega),?_⟩
      refine List.mem_flatMap.mpr ⟨c.quant,List.mem_range.mpr (by omega),?_⟩
      have nq : totalR cs = 0 → totalQ cs = 0 := by
        intro h
        rw [den.1.mp h];rfl
      have cond : ¬(totalR cs = 0 ∧ c.quant ≠ c.quant + totalQ cs) := by
        rintro ⟨e,h⟩;exact h (by rw [nq e,Nat.add_zero])
      simp only [show c.negs+1+totalR cs-1-c.negs = totalR cs by omega,
        Bool.and_eq_true,beq_iff_eq,bne_iff_ne,cond,ite_false]
      refine List.mem_flatMap.mpr ⟨c.leaves-1,List.mem_range.mpr (by omega),?_⟩
      have test : (totalR cs == 0) = (c.leaves == c.leaves + totalA cs) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        rw [den.1,←den.2]
        omega
      simp only [show c.leaves-1+1 = c.leaves by omega,test,Nat.add_sub_cancel_left]
      rw [ite_eq_right (fun h => h rfl)]
      refine List.mem_flatMap.mpr ⟨c.shape,?_,List.mem_map.mpr ⟨_,ih rest (by omega) (by omega),rfl⟩⟩
      cases c with | mk k as ds =>
      rw [quant] at bound
      rw [negs] at fuel
      apply grow_mem hc (by omega) (fun _ => valid)
      apply ih (admit_kids hc)
      · unfold totalQ;omega
      · unfold totalR;omega

theorem schedule_complete [Images S] {b : Block} (h : Root S b) (w : b.weight ≤ 57) :
    b.shape ∈ schedule := by
  obtain ⟨lq,uq,la,ua,lr,ur,hqa,budget⟩ := h.budget w
  refine List.mem_flatMap.mpr ⟨(b.quant,b.leaves,b.negs),?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨b.quant,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨b.leaves,List.mem_range.mpr (by omega),?_⟩
    exact List.mem_filterMap.mpr ⟨b.negs,List.mem_range.mpr (by omega),by simp [lq,hqa,lr,budget]⟩
  · cases b with | mk k as cs =>
    rw [quant] at uq
    apply grow_mem h.1 (by omega) (by simp)
    apply forests_mem _ (admit_kids h.1)
    · unfold totalQ;omega
    · rw [negs]; exact Nat.le_refl _

end Shape
end Rayo
