import Boundary
import Rayo.Batch

/-! Separate boundary calculation. The threshold proof does not import this
module. Only inputs at least three must be excluded in this calculation. -/
namespace Rayo.Edge
open Rayo55 Rayo55.Frame Rayo55.Boundary
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

def Worry (S : Type u) [Frame S] (b : Block) :=
  b.scope 1 ∧ ¬Larger (S := S) b.holds

def Critical (S : Type u) [Frame S] (b : Block) :=
  Block.Tight 1 (fun _ : Env S => True) b ∧ Worry S b

theorem Critical.base {b : Block} (h : Critical S b) : Block.Root S b :=
  ⟨h.1,h.2.1,fun ha => h.2.2 (fun n => ha (n+1))⟩

def upper (S : Type u) [Frame S] :=
  ∀ p : Form, p.within 1 → p.len ≤ 55 → Larger (S := S) p.holds

theorem reduce (h : ∀ b, Critical S b → b.weight ≤ 58 → False) : upper S := by
  intro p hp hl
  apply Classical.byContradiction
  intro hn
  have worry : Worry S p.block := by
    have e : p.block.holds = (p.holds : S → Prop) :=
      funext fun _ => propext (p.block_eval _)
    exact ⟨Form.block_scope hp,e.symm ▸ hn⟩
  obtain ⟨b,hb,lo,mi⟩ := Block.best (P := Worry S) ⟨p.block,worry⟩
  refine h b ⟨⟨by decide,hb.1,?_,?_,?_⟩,hb⟩
    (Nat.le_trans (lo _ worry) (by rw [Form.block_cost];omega))
  · apply Classical.byContradiction
    intro hh
    exact hb.2 (Boundary.neg fun n hx => hh ⟨_,trivial,hx⟩)
  · apply Classical.byContradiction
    intro hh
    exact hb.2 (Boundary.pos fun n => Classical.byContradiction fun h' => hh ⟨_,trivial,h'⟩)
  · intro d hd he
    have e : (d.holds : S → Prop) = b.holds := funext fun x => propext (he _ trivial)
    exact mi d ⟨hd,by rw [e];exact hb.2⟩

theorem exact55 (h : upper S) : rayo S 55 = 3 := by
  refine Nat.le_antisymm ((rayo_le_iff S _ _).mpr ?_) (upper55 S (Nat.le_refl _))
  rintro m ⟨p,hs,hl,hu⟩
  match m with
  | 0 | 1 | 2 => decide
  | n+3 => exact (h p hs hl n hu).elim

def headers : List Header := [(4,3,8),(4,4,6),(4,5,4),(4,6,2),(7,4,2)]
def all := headers.flatMap batches
def region (a b : Nat) := ((all.take b).drop a).flatten

variable [Images S] {b : Block}

theorem counts (h : Critical S b) (w : b.weight = 58) :
    (b.quant,b.leaves,b.negs) ∈ headers := by
  obtain ⟨l,v,r⟩ := h.base.counts
  rw [Block.cost] at w
  simp [headers]
  omega

theorem scheduled (h : Critical S b) (w : b.weight = 58) : b.shape ∈ all.flatten := by
  have hh := counts h w
  have le : b.quant ≤ 7 := by simp [headers] at hh;omega
  have hs : b.shape ∈ Shape.all b.quant b.leaves b.negs := by
    cases b with | mk k as cs =>
      rw [Block.quant] at le
      apply Shape.grow_mem h.1 (by omega) (by simp)
      apply Shape.forests_mem _ (Shape.admit_kids h.1)
      · unfold Shape.totalQ;omega
      · rw [Block.negs];exact Nat.le_refl _
  rw [←split_flat (Shape.all b.quant b.leaves b.negs)] at hs
  obtain ⟨l,hl,hb⟩ := List.mem_flatten.mp hs
  exact List.mem_flatten.mpr ⟨l,List.mem_flatMap.mpr ⟨_,hh,hl⟩,hb⟩

theorem tower_four (n : Nat) (x : S) (hx : x = num (n+3)) :
    tower (exchange zero x) 4 x ≠ x := by
  let f := exchange zero x
  have m1 : tower f 3 (num 2) ∈ᵥ tower f 4 x :=
    in_image.mpr ⟨_,hx.symm ▸ Boundary.two n,rfl⟩
  have m2 : tower f 2 (num 1) ∈ᵥ tower f 3 (num 2) :=
    in_image.mpr ⟨_,step _,rfl⟩
  have m3 : x ∈ᵥ tower f 2 (num 1) :=
    in_image.mpr ⟨zero,self_s _,by simp [f,tower,exchange]⟩
  intro e
  change tower f 4 x = x at e
  rw [e] at m1
  exact no_three m3 m2 m1

def levelFour (b : Block) : Bool :=
  let g := b.graph
  let a := (List.range b.quant).foldl (fun v _ => Block.spread g v)
    ((Array.replicate (b.quant+1) 0).setIfInBounds 0 4)
  let w (i : Nat) := a[i]?.getD 0
  w 0 == 4 && g.all (fits w)

theorem level_good (h : levelFour b) : Larger (S := S) b.holds := by
  simp only [levelFour,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  intro n u
  let x : S := num (n+3)
  have m := (Block.permute_levels (b := b) (w := fun _ => 0) (i := 1)
    (invol_exchange zero x) h.2 (fun _ => x)).mp u.1
  simp only [Function.comp_def,h.1] at m
  exact tower_four n x rfl (u.2 _ m)

def visit {δ : Type} (s : Shape) : Visit Block δ :=
  Visit.whereOk (rules.visit s) (fun b => !levelFour b)

def check {δ : Type} (ss : List Shape) : Visit Block δ :=
  Visit.bind (Visit.ofList ss) visit

theorem covers {δ : Type} (h : Critical S b) (w : b.weight = 58) :
    Visit.Covers (δ := δ) (visit b.shape) b := by
  have hh := counts h w
  have le : b.quant ≤ 7 := by simp [headers] at hh;omega
  have mix : rules.layout b.shape := by
    simp only [rules,Shape.mixed,shape_uniform,Bool.not_eq_true',Bool.eq_false_iff,Ne,Bool.or_eq_true]
    exact fun z => z.elim (fun e => h.base.2.2 (Block.pure_avoids ((Block.pureTest_iff _ _).mp e)))
      (fun e => h.base.2.2 (Block.pure_avoids ((Block.pureTest_iff _ _).mp e)))
  unfold visit
  apply Visit.Covers.whereOk
  · rw [Rules.visit,ite_eq_left mix]
    apply Visit.Covers.whereOk _ h.base.keep
    exact Rules.plan_covers (Rayo.sound S) h.1 (by simp [Below]) (by omega)
  · rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact fun t => h.2.2 (level_good t)

def Tested (S : Type u) [Frame S] (ss : List Shape) :=
  ∀ b, Critical S b → b.weight = 58 → b.shape ∈ ss → False

theorem checked {δ : Type} {ss} {verify : Block → δ → Option δ} (valid :
    ∀ b i j, verify b i = some j → Larger (S := S) b.holds)
    (passed : ∃ i j, check ss verify i = some j) : Tested S ss := by
  intro b h w hs
  obtain ⟨i,j,he⟩ := passed
  obtain ⟨x,y,hy⟩ := ((Visit.ofList_covers hs).bind (covers h w)) verify i j he
  exact h.2.2 (valid b x y hy)

theorem combine (main : Rules.Tested S rules Shape.schedule) (done : Tested S all.flatten) :
    rayo S 55 = 3 := by
  apply exact55
  apply reduce
  intro b h w
  by_cases low : b.weight ≤ 57
  · exact main b h.base low (Shape.schedule_complete h.base low)
  · have e : b.weight = 58 := by omega
    exact done b h e (scheduled h e)

end Rayo.Edge
