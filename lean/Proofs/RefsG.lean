import Rayo.RefTools

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples
namespace Rayo.Proofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def T570 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,1,true⟩,⟨0,2,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]
def R570 : Ref := ⟨.unit,T570⟩

theorem valid570 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R570 := by
  let x : S := sing zero
  change T570.holds x
  rw [←Block.form_holds]
  simp only [T570,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(c = b ∧ c ∈ᵥ a)) ∧ ¬(c = x)))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,h⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact h ⟨b,fun t => t.2 ⟨rfl,hb⟩,fun e =>
      (pmem.mp hb).elim (fun z => one_ne (e.symm.trans z)) (fun z => apart x (e.symm.trans z))⟩
  · exact h ⟨c,fun t => t.1 hc,ne⟩

def T576 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,3,false⟩,⟨1,2,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]
def R576 : Ref := ⟨.unit,T576⟩

theorem valid576 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R576 := by
  let x : S := sing zero
  change T576.holds x
  rw [←Block.form_holds]
  simp only [T576,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(c ∈ᵥ x ∧ b ∈ᵥ a)) ∧ ¬(c = x)))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,h⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact h ⟨zero,fun t => t.2 ⟨self_s _,hb⟩,one_ne.symm⟩
  · exact h ⟨c,fun t => t.1 hc,ne⟩

def T900 : Block := .mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]
def R900 : Ref := ⟨.unit,T900⟩

theorem valid900 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R900 := by
  let x : S := sing zero
  change T900.holds x
  rw [←Block.form_holds]
  simp only [T900,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(x ∈ᵥ a) ∧ ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a)) ∧ ¬(c = x)))
  refine ⟨pair zero (sing x),fun hx => (pmem.mp hx).elim one_ne (apart x),?_⟩
  rintro ⟨b,h⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact h ⟨zero,fun t => t.2 hb,one_ne.symm⟩
  · exact h ⟨c,fun t => t.1 hc,ne⟩

def T993 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩] []],.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨1,3,true⟩] []]]]]
def R993 : Ref := ⟨.unit,T993⟩

theorem valid993 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R993 := by
  let x : S := sing zero
  change T993.holds x
  rw [←Block.form_holds]
  simp only [T993,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a)) ∧ ¬(c ∈ᵥ a ∧ ¬(b = x))))
  refine ⟨x,?_⟩
  rintro ⟨b,h⟩
  rcases pair_bound zero b with hb|⟨c,hc,ne⟩
  · rcases pmem.mp hb with rfl|rfl
    · exact h ⟨x,fun t => t.2 (self_s _),fun t => ir x t.1⟩
    · exact h ⟨zero,fun t => t.1 (self_s _),fun t => t.2 rfl⟩
  · exact h ⟨c,fun t => t.1 hc,fun t => ne (smem.mp t.1)⟩

def T1014 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,3,false⟩] []],.mk 0 [⟨0,3,true⟩] [.mk 0 [⟨1,2,true⟩] []]]]]
def R1014 : Ref := ⟨.unit,T1014⟩

theorem valid1014 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1014 := by
  let x : S := sing zero
  change T1014.holds x
  rw [←Block.form_holds]
  simp only [T1014,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ x)) ∧ ¬(c = x ∧ ¬(b = a))))
  refine ⟨sing x,?_⟩
  rintro ⟨b,h⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · rcases pmem.mp hb with rfl|rfl
    · exact h ⟨zero,fun t => t.2 (self_s _),fun t => one_ne t.1.symm⟩
    · exact h ⟨x,fun t => t.1 (self_s _),fun t => t.2 rfl⟩
  · exact h ⟨c,fun t => t.1 hc,fun t => ne t.1⟩

def T1034 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,true⟩] [],.mk 0 [⟨1,3,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]
def R1034 : Ref := ⟨.unit,T1034⟩

theorem valid1034 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1034 := by
  let x : S := sing zero
  change T1034.holds x
  rw [←Block.form_holds]
  simp only [T1034,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b = a) ∧ ¬(b ∈ᵥ x)) ∧ ¬(c = x)))
  refine ⟨sing x,?_⟩
  rintro ⟨b,h⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · refine h ⟨zero,?_,one_ne.symm⟩
    intro t
    rcases pmem.mp hb with rfl|e
    · exact t.2.2 (self_s _)
    · exact t.2.1 e
  · exact h ⟨c,fun t => t.1 hc,ne⟩

def T3566 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] [],.mk 0 [⟨2,1,false⟩,⟨3,0,false⟩] []]]]
def R3566 : Ref := ⟨.unit,T3566⟩

theorem valid3566 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3566 := by
  let x : S := sing zero
  change T3566.holds x
  rw [←Block.form_holds]
  simp only [T3566,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x) ∧ ¬(a ∈ᵥ b ∧ x ∈ᵥ c)))
  let a := pair zero (sing x)
  have xa : ¬x ∈ᵥ a := fun y => (pmem.mp y).elim one_ne (apart x)
  have ne : a ≠ x := pair_distinct _
  refine ⟨a,?_⟩
  rintro ⟨b,ba,h⟩
  by_cases ab : a ∈ᵥ b
  · exact h ⟨a,ab,ne,fun t => xa t.2⟩
  obtain ⟨c,hc,hne⟩ := (pair_bound x b).resolve_left ba
  exact h ⟨c,hc,hne,fun t => ab t.1⟩

def T3974 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] [.mk 0 [⟨1,2,false⟩] []]]]]
def R3974 : Ref := ⟨.unit,T3974⟩

theorem valid3974 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3974 := by
  let x : S := sing zero
  change T3974.holds x
  rw [←Block.form_holds]
  simp only [T3974,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ a ∧ b ∈ᵥ x) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x ∧ ¬(b ∈ᵥ a))))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,z,h⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · rcases pmem.mp hb with rfl|rfl
    · exact z ⟨fst_p _ _,self_s _⟩
    · exact h ⟨x,self_s _,fun t => t.2 hb⟩
  · exact h ⟨c,hc,fun t => ne t.1⟩

def T5739 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [] [.mk 0 [⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨1,2,true⟩] []]]]]
def R5739 : Ref := ⟨.unit,T5739⟩

theorem valid5739 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R5739 := by
  let x : S := sing zero
  change T5739.holds x
  rw [←Block.form_holds]
  simp only [T5739,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, x ∈ᵥ a ∧ ¬(∃ b, ¬(b ∈ᵥ x) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ ¬(b = a))))
  refine ⟨sing x,self_s _,?_⟩
  rintro ⟨b,bx,h⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · rcases pmem.mp hb with rfl|rfl
    · exact bx (self_s _)
    · exact h ⟨x,self_s _,fun t => t.2 rfl⟩
  · exact h ⟨c,hc,fun t => ne (smem.mp t.1)⟩

def T5741 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [] [.mk 0 [⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] [.mk 0 [⟨1,2,false⟩] []]]]]
def R5741 : Ref := ⟨.unit,T5741⟩

theorem valid5741 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R5741 := by
  let x : S := sing zero
  change T5741.holds x
  rw [←Block.form_holds]
  simp only [T5741,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, x ∈ᵥ a ∧ ¬(∃ b, ¬(b ∈ᵥ x) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x ∧ ¬(b ∈ᵥ a))))
  refine ⟨pair x (sing x),fst_p _ _,?_⟩
  rintro ⟨b,bx,h⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · rcases pmem.mp hb with rfl|rfl
    · exact bx (self_s _)
    · exact h ⟨x,self_s _,fun t => t.2 (snd_p _ _)⟩
  · exact h ⟨c,hc,fun t => ne t.1⟩

def T5751 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [.mk 0 [⟨0,2,true⟩] []],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] []]]]
def R5751 : Ref := ⟨.unit,T5751⟩

theorem valid5751 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R5751 := by
  let x : S := sing zero
  change T5751.holds x
  rw [←Block.form_holds]
  simp only [T5751,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, x ∈ᵥ a ∧ ¬(∃ b, ¬(b ∈ᵥ a ∧ ¬(b = x)) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x)))
  refine ⟨triple x zero (sing x),(insert_iff _ _ _).mpr (.inl rfl),?_⟩
  rintro ⟨b,z,h⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact z ⟨(insert_iff _ _ _).mpr (.inr hb),fun e =>
      (pmem.mp hb).elim (fun p => one_ne (e.symm.trans p)) (fun p => apart x (e.symm.trans p))⟩
  · exact h ⟨c,hc,ne⟩

def T894 : Block := .mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,3,false⟩] []],.mk 0 [⟨0,2,true⟩] []]]]
def R894 : Ref := ⟨.hole,T894⟩

theorem valid894 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R894 := by
  let x : S := pair zero (sing (sing zero))
  change T894.holds x
  rw [←Block.form_holds]
  simp only [T894,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(a ∈ᵥ x) ∧ ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ x)) ∧ ¬(c = a)))
  let a := sing (zero : S)
  refine ⟨a,fun m => (pmem.mp m).elim one_ne (apart _),?_⟩
  rintro ⟨b,h⟩
  rcases pair_bound a b with hb|⟨c,hc,ne⟩
  · exact h ⟨zero,fun t => t.2 hb,one_ne.symm⟩
  · exact h ⟨c,fun t => t.1 hc,ne⟩

def T996 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩] []],.mk 0 [⟨0,2,true⟩] [.mk 0 [⟨1,3,true⟩] []]]]]
def R996 : Ref := ⟨.pairless,T996⟩

theorem valid996 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R996 := by
  let x : S := sing (sing zero)
  change T996.holds x
  rw [←Block.form_holds]
  simp only [T996,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a)) ∧ ¬(c = a ∧ ¬(b = x))))
  let a := sing (zero : S)
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  rcases pair_bound a b with hb|⟨c,hc,ne⟩
  · rcases pmem.mp hb with rfl|rfl
    · exact h ⟨zero,fun t => t.2 (self_s _),fun t => one_ne t.1.symm⟩
    · exact h ⟨a,fun t => t.1 (self_s _),fun t => t.2 rfl⟩
  · exact h ⟨c,fun t => t.1 hc,fun t => ne t.1⟩

def T1028 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩] [],.mk 0 [⟨1,3,true⟩] []],.mk 0 [⟨0,2,true⟩] []]]]
def R1028 : Ref := ⟨.pairless,T1028⟩

theorem valid1028 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1028 := by
  let x : S := sing (sing zero)
  change T1028.holds x
  rw [←Block.form_holds]
  simp only [T1028,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a) ∧ ¬(b = x)) ∧ ¬(c = a)))
  let a := sing (zero : S)
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  rcases pair_bound a b with hb|⟨c,hc,ne⟩
  · refine h ⟨zero,?_,one_ne.symm⟩
    intro t
    rcases pmem.mp hb with rfl|e
    · exact t.2.1 (self_s _)
    · exact t.2.2 e
  · exact h ⟨c,fun t => t.1 hc,ne⟩

def refsG : List Ref := [R570,R576,R900,R993,R1014,R1034,R3566,R3974,R5739,R5741,R5751,R894,R996,R1028]
theorem refsG_checked {S : Type u} [Frame S] [Images S] [Unions S] :
    ∀ r ∈ refsG, Ref.Valid S r := by
  unfold refsG
  refine List.forall_mem_cons.mpr ⟨valid570,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid576,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid900,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid993,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1014,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1034,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3566,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3974,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid5739,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid5741,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid5751,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid894,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid996,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1028,?_⟩
  simp

end Rayo.Proofs
