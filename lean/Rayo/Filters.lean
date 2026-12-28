import Rayo.Ancestor
namespace Rayo
open Rayo55 Rayo55.Frame
universe u

def Shape.uniform (p : Bool) : Shape → Bool
  | .node k _ cs => (k == 0 || p) && cs.all (Shape.uniform (!p))

theorem shape_uniform (b : Block) (p : Bool) : b.shape.uniform p = b.pureTest p := by
  induction b using Block.treeInd generalizing p with
  | node k as cs ih =>
    simp only [Block.shape,Shape.uniform,Block.pureTest,List.all_map]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,Function.comp_apply]
    exact forall_congr' fun c => forall_congr' fun hc => by rw [ih c hc]

def Shape.mixed (s : Shape) := !(s.uniform true || s.uniform false)

namespace Block

def hit (i : Nat) (e : Event) : Bool :=
  e.a.l == i+e.d || e.a.r == i+e.d

def rightAt (i : Nat) (e : Event) : Bool :=
  !e.a.eq && e.a.r == i+e.d && e.a.l != i+e.d

@[simp] theorem hit_iff {i e} : hit i e ↔ touches i e := by simp [hit,touches]
@[simp] theorem rightAt_iff {i e} : rightAt i e ↔ rhs i e := by simp [rightAt,rhs,and_assoc]

def singleOK (i : Nat) : List Event → Bool
  | [] => false
  | [e] =>
    e.a.l == e.a.r || e.a.l < e.d || e.a.r < e.d ||
      (!e.a.eq && e.a.l == i+e.d && e.pos)
  | _ => true

def unpinned (i : Nat) (as : List Atom) (xs : List Event) : Bool :=
  as.all fun a => a.eq || a.r != i || xs.any fun e => e.pos && e.a.l != a.l+e.d

def uses (as : List Atom) (xs : List Event) (i : Nat) : Bool :=
  let ys := xs.filter (hit i)
  singleOK i ys &&
  (!(ys.all (rightAt i)) ||
    (ys.any (·.pos) && (ys.any fun e => !e.pos || e.a.l < e.d) && unpinned i as ys))

def swap (i j v : Nat) := if v = i then j else if v = j then i else v

def alpha (b : Block) : Bool :=
  (List.range (b.vars-1)).all fun i =>
    let t := relabel b.vars b.atoms b.kids (swap i (i+1))
    !t.stamp.lex b.stamp

def finish (_ : Nat) (_ : List Atom) (b : Block) : Bool :=
  if b.vars == 0 then true else
  let es := events b.atoms b.kids
  (List.range b.vars).all (uses b.atoms es) && (b.vars == 1 || alpha b)

def adjacent (a b : Block) : Bool :=
  !(b.stamp ++ a.stamp).lex (a.stamp ++ b.stamp)

def mono (p : Bool) (es : List Event) : Bool :=
  es.all fun e => !hit 0 e || (rightAt 0 e && e.pos == p)

def spread (es : List Atom) (w : Array Nat) : Array Nat :=
  es.foldl (fun v a =>
    let l := v[a.l]?.getD 0
    let r := v[a.r]?.getD 0
    let inc := if a.eq then 0 else 1
    if l == 0 && r != 0 then v.setIfInBounds a.l (r-inc)
    else if r == 0 && l != 0 then v.setIfInBounds a.r (l+inc)
    else v) w

def findLabels (es : List Atom) (q : Nat) : Env Nat :=
  let w := (List.range q).foldl (fun v _ => spread es v)
    ((Array.replicate (q+1) 0).setIfInBounds 0 3)
  fun i => w[i]?.getD 0

def levelTest (b : Block) : Bool :=
  let g := b.graph
  let w := findLabels g b.quant
  w 0 == 3 && g.all (fits w)

def keep (b : Block) : Bool :=
  let es := b.scan 0 true
  !(mono true es || mono false es || levelTest b)

variable {S : Type u} [Frame S] {C : Env S → Prop}
  {n k i : Nat} {as : List Atom} {cs : List Block}

theorem Tight.single_test (h : Tight n C (.mk k as cs)) (hi : i < k) :
    singleOK i ((events as cs).filter (hit i)) := by
  have mem (e) : e ∈ (events as cs).filter (hit i) ↔ e ∈ events as cs ∧ touches i e := by simp
  cases hs : (events as cs).filter (hit i) with
  | nil =>
    obtain ⟨e,he,ht⟩ := h.used hi
    have := (mem e).mpr ⟨he,ht⟩
    simp [hs] at this
  | cons e es =>
    cases es with
    | cons => rfl
    | nil =>
      have t := ((mem e).mp (by simp [hs])).2
      have only : ∀ f ∈ events as cs, touches i f → f = e := by
        intro f hf ht
        have m := (mem f).mpr ⟨hf,ht⟩
        simpa [hs] using m
      by_cases ne : e.a.l = e.a.r
      · simp [singleOK,ne]
      by_cases hl : e.a.l < e.d
      · simp [singleOK,hl]
      by_cases hr : e.a.r < e.d
      · simp [singleOK,hr]
      obtain ⟨a,b,c⟩ := h.leaf hi t only ne ⟨by omega,by omega⟩
      simp [singleOK,a,b,c]

theorem Tight.uses (h : Tight n C (.mk k as cs)) (hi : i < k) :
    Block.uses as (events as cs) i := by
  let es := (events as cs).filter (hit i)
  simp only [Block.uses,Bool.and_eq_true]
  refine ⟨h.single_test hi,?_⟩
  by_cases allR : es.all (rightAt i)
  · have hr : ∀ e ∈ events as cs, touches i e → rhs i e :=
      fun e he ht => rightAt_iff.mp (List.all_eq_true.mp allR e
        (List.mem_filter.mpr ⟨he,hit_iff.mpr ht⟩))
    rw [Bool.or_eq_true]
    right
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_,?_⟩,?_⟩
    · obtain ⟨e,he,ht,hp⟩ := h.positive_rhs hi hr
      exact List.any_eq_true.mpr ⟨e,List.mem_filter.mpr ⟨he,hit_iff.mpr ht⟩,hp⟩
    · by_cases hpos : ∀ e ∈ events as cs, touches i e → e.pos = true
      · obtain ⟨e,he,ht,hl⟩ := h.unbounded_rhs hi (fun e he ht => ⟨hr e he ht,hpos e he ht⟩)
        exact List.any_eq_true.mpr ⟨e,List.mem_filter.mpr ⟨he,hit_iff.mpr ht⟩,by simp [hl]⟩
      · apply Classical.byContradiction
        intro bad
        exact hpos (fun e he ht => Classical.byContradiction fun hp =>
          bad (List.any_eq_true.mpr ⟨e,List.mem_filter.mpr ⟨he,hit_iff.mpr ht⟩,by simp [hp]⟩))
    · apply List.all_eq_true.mpr
      rintro ⟨j,v,eq⟩ ha
      by_cases e : v = i
      · subst v
        cases eq
        · obtain ⟨e,he,ht,hp,ne⟩ := h.unpinned hi ha hr
          have wh : e ∈ es := List.mem_filter.mpr ⟨he,hit_iff.mpr ht⟩
          exact by
            simp only [Bool.false_or, bne_self_eq_false]
            exact List.any_eq_true.mpr ⟨e,wh,by simp [hp,ne]⟩
        · rfl
      · simp [e]
  · simp only [Bool.not_eq_true',Bool.or_eq_true]
    exact .inl (Bool.eq_false_iff.mpr allR)

theorem Tight.alpha (h : Tight n C (.mk k as cs)) : Block.alpha (.mk k as cs) := by
  apply List.all_eq_true.mpr
  intro i hi
  have hlt : i < k-1 := List.mem_range.mp hi
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro ht
  have hf : ∀ j, k ≤ j → swap i (i+1) j = j := by
    intro j hj; simp [swap,show j ≠ i by omega,show j ≠ i+1 by omega]
  have inv : ∀ j, swap i (i+1) (swap i (i+1) j) = j := by
    intro j
    unfold swap
    split <;> split <;> (try split) <;> (try split) <;> omega
  exact h.permute _ hf inv (List.lex_eq_true_iff_lt.mp ht)

theorem Tight.finish (h : Tight n C (.mk k as cs)) (ps : List Atom) :
    Block.finish n ps (.mk k as cs) := by
  unfold Block.finish
  split
  · rfl
  · simp only [vars,atoms,kids,Bool.and_eq_true,Bool.or_eq_true]
    exact ⟨List.all_eq_true.mpr (fun _ hi => h.uses (List.mem_range.mp hi)),.inr h.alpha⟩

theorem mono_iff {es p} (h : mono p es) : ∀ e ∈ es, oneWay p e := by
  intro e he ht
  have t := List.all_eq_true.mp h e he
  simpa [hit_iff.mpr ht,hit_iff,ht] using t

theorem level_ok [Images S] {b : Block} (h : levelTest b) : Avoids (S := S) b.holds := by
  simp only [levelTest,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  exact levels_avoid h.1 h.2

theorem Root.keep [Images S] {b : Block} (h : Root S b) : Block.keep b := by
  simp only [Block.keep,Bool.not_eq_true',Bool.eq_false_iff,Ne,Bool.or_eq_true]
  rintro ((m|m)|l)
  · exact h.2.2 (monotone_avoids h.2.1 (mono_iff m))
  · exact h.2.2 (monotone_avoids h.2.1 (mono_iff m))
  · exact h.2.2 (level_ok l)

end Block

def rules : Rules :=
  ⟨Shape.mixed,Ancestor.check,Block.adjacent,Block.finish,Block.keep⟩

theorem sound (S : Type u) [Frame S] [Images S] : Sound S rules := by
  constructor
  · intro b h _
    simp only [rules,Shape.mixed,shape_uniform,Bool.not_eq_true',Bool.eq_false_iff,Ne,Bool.or_eq_true]
    exact fun z => z.elim (fun e => h.2.2 (Block.pure_avoids ((Block.pureTest_iff _ _).mp e)))
      (fun e => h.2.2 (Block.pure_avoids ((Block.pureTest_iff _ _).mp e)))
  · exact fun h hc => Ancestor.check_complete h hc
  · intro n k C as l a b r h
    simp only [rules,Block.adjacent,Bool.not_eq_true',Bool.eq_false_iff,Ne,List.lex_eq_true_iff_lt]
    exact h.siblings
  · intro n b C ps h _
    cases b; exact h.finish ps
  · exact fun h _ => h.keep

end Rayo
