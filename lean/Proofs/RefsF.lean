import Rayo.RefTools

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples
namespace Rayo.Proofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def T196 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨3,0,false⟩] [],.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]
def R196 : Ref := ⟨.emptySet,T196⟩

theorem valid196 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R196 := by
  let x : S := zero
  change T196.holds x
  rw [←Block.form_holds]
  simp only [T196,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(x ∈ᵥ c) ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c))))
  obtain ⟨a,u,v⟩ := tower_zero S
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨sing b,(v b ba).2,(v _ (v b ba).2).1,fun t => t.2 (self_s _)⟩
  · exact h ⟨sing (sing zero),u,not_02,fun t => ba t.1⟩

def T572 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,2,false⟩,⟨1,0,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]
def R572 : Ref := ⟨.emptySet,T572⟩

theorem valid572 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R572 := by
  let x : S := zero
  change T572.holds x
  rw [←Block.form_holds]
  simp only [T572,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(c ∈ᵥ a ∧ b ∈ᵥ c)) ∧ ¬(c = x)))
  let d := pair zero (sing x)
  refine ⟨sing d,?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨d,fun t => t.2 ⟨self_s _,hb⟩,pair_distinct _⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T573 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,2,false⟩,⟨1,2,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]
def R573 : Ref := ⟨.emptySet,T573⟩

theorem valid573 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R573 := by
  let x : S := zero
  change T573.holds x
  rw [←Block.form_holds]
  simp only [T573,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(c ∈ᵥ a ∧ b ∈ᵥ a)) ∧ ¬(c = x)))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨sing x,fun t => t.2 ⟨snd_p _ _,hb⟩,one_ne⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T574 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,2,true⟩,⟨1,0,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]
def R574 : Ref := ⟨.emptySet,T574⟩

theorem valid574 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R574 := by
  let x : S := zero
  change T574.holds x
  rw [←Block.form_holds]
  simp only [T574,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(c = a ∧ b ∈ᵥ c)) ∧ ¬(c = x)))
  let d := pair zero (sing x)
  refine ⟨d,?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨d,fun t => t.2 ⟨rfl,hb⟩,pair_distinct _⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T587 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩,⟨2,0,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]
def R587 : Ref := ⟨.emptySet,T587⟩

theorem valid587 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R587 := by
  let x : S := zero
  change T587.holds x
  rw [←Block.form_holds]
  simp only [T587,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a ∧ a ∈ᵥ c)) ∧ ¬(c = x)))
  let a := pair zero (sing x)
  refine ⟨a,?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨sing a,fun t => t.2 ⟨hb,self_s _⟩,ne_iff_mem.mpr ⟨_,self_s _⟩⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T590 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩,⟨3,0,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]
def R590 : Ref := ⟨.emptySet,T590⟩

theorem valid590 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R590 := by
  let x : S := zero
  change T590.holds x
  rw [←Block.form_holds]
  simp only [T590,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a ∧ x ∈ᵥ c)) ∧ ¬(c = x)))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨sing x,fun t => t.2 ⟨hb,self_s _⟩,one_ne⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T626 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] []],.mk 0 [⟨0,1,true⟩,⟨0,2,false⟩] []]]]]
def R626 : Ref := ⟨.emptySet,T626⟩

theorem valid626 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R626 := by
  let x : S := zero
  change T626.holds x
  rw [←Block.form_holds]
  simp only [T626,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b ∧ ¬(c = x)) ∧ ¬(c = b ∧ c ∈ᵥ a))))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨b,fun t => t.2 ⟨rfl,hb⟩⟩
  · exact v ⟨c,fun t => t.1 ⟨hc,ne⟩⟩

def T977 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩] []],.mk 0 [⟨0,3,true⟩] [],.mk 0 [⟨1,0,false⟩] []]]]
def R977 : Ref := ⟨.emptySet,T977⟩

theorem valid977 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R977 := by
  let x : S := zero
  change T977.holds x
  rw [←Block.form_holds]
  simp only [T977,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a)) ∧ ¬(c = x) ∧ ¬(b ∈ᵥ c)))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨sing (sing b),fun t => t.2 hb,ne_iff_mem.mpr ⟨_,self_s _⟩,
      fun t => apart b (smem.mp t)⟩
  · exact v ⟨c,fun t => t.1 hc,ne,cycle hc⟩

def T994 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩] []],.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨3,0,false⟩] []]]]]
def R994 : Ref := ⟨.emptySet,T994⟩

theorem valid994 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R994 := by
  let x : S := zero
  change T994.holds x
  rw [←Block.form_holds]
  simp only [T994,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a)) ∧ ¬(c ∈ᵥ a ∧ ¬(x ∈ᵥ c))))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨sing x,fun t => t.2 hb,fun t => t.2 (self_s _)⟩
  · refine v ⟨c,fun t => t.1 hc,?_⟩
    rintro ⟨ca,nc⟩
    rcases pmem.mp ca with e|rfl
    · exact ne e
    · exact nc (self_s _)

def T1061 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨3,0,false⟩] []]],.mk 0 [⟨0,3,true⟩] []]]]
def R1061 : Ref := ⟨.emptySet,T1061⟩

theorem valid1061 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1061 := by
  let x : S := zero
  change T1061.holds x
  rw [←Block.form_holds]
  simp only [T1061,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a ∧ ¬(x ∈ᵥ c))) ∧ ¬(c = x)))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨sing (sing zero),fun t => t.2 ⟨hb,not_02⟩,h2zero⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T1492 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨3,1,false⟩] []]]]]
def R1492 : Ref := ⟨.emptySet,T1492⟩

theorem valid1492 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1492 := by
  let x : S := zero
  change T1492.holds x
  rw [←Block.form_holds]
  simp only [T1492,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ x ∈ᵥ b))))
  obtain ⟨a,_,ini,u⟩ := containing x
  refine ⟨a,?_⟩
  rintro ⟨b,v⟩
  by_cases ba : b ∈ᵥ a
  · exact v ⟨pair b x,(u b ba).2,snd_p _ _,fun t => t.2 ⟨fst_p _ _,(u b ba).1⟩⟩
  · exact v ⟨sing x,ini,self_s _,fun t => ba t.1⟩

def T3207 : Block := .mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨3,1,false⟩] []]]]]
def R3207 : Ref := ⟨.emptySet,T3207⟩

theorem valid3207 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3207 := by
  let x : S := zero
  change T3207.holds x
  rw [←Block.form_holds]
  simp only [T3207,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(x ∈ᵥ a) ∧ ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ x ∈ᵥ b))))
  obtain ⟨a,xa,ini,u⟩ := containing x
  refine ⟨a,xa,?_⟩
  rintro ⟨b,v⟩
  by_cases ba : b ∈ᵥ a
  · exact v ⟨pair b x,(u b ba).2,fun t => t.2 ⟨fst_p _ _,(u b ba).1⟩⟩
  · exact v ⟨sing x,ini,fun t => ba t.1⟩

def T3243 : Block := .mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]
def R3243 : Ref := ⟨.emptySet,T3243⟩

theorem valid3243 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3243 := by
  let x : S := zero
  change T3243.holds x
  rw [←Block.form_holds]
  simp only [T3243,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(x ∈ᵥ a) ∧ ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c))))
  obtain ⟨a,xa,ini,u⟩ := containing x
  refine ⟨a,xa,?_⟩
  rintro ⟨b,v⟩
  by_cases ba : b ∈ᵥ a
  · exact v ⟨pair b x,(u b ba).2,snd_p _ _,fun t => t.2 (fst_p _ _)⟩
  · exact v ⟨sing x,ini,self_s _,fun t => ba t.1⟩

def T3546 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] [],.mk 0 [⟨1,2,true⟩,⟨3,0,false⟩] []]]]
def R3546 : Ref := ⟨.emptySet,T3546⟩

theorem valid3546 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3546 := by
  let x : S := zero
  change T3546.holds x
  rw [←Block.form_holds]
  simp only [T3546,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x) ∧ ¬(b = a ∧ x ∈ᵥ c)))
  let d := sing (sing x)
  let a := add d (pair zero (sing x))
  refine ⟨a,?_⟩
  rintro ⟨b,ba,v⟩
  by_cases e : b = a
  · subst b
    exact v ⟨d,(insert_iff _ _ _).mpr (.inl rfl),h2zero,fun t => not_02 t.2⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact ba ((insert_iff _ _ _).mpr (.inr hb))
  · exact v ⟨c,hc,ne,fun t => e t.1⟩

def T4504 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩] []],.mk 0 [⟨1,0,false⟩,⟨3,1,false⟩] []]]]
def R4504 : Ref := ⟨.emptySet,T4504⟩

theorem valid4504 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4504 := by
  let x : S := zero
  change T4504.holds x
  rw [←Block.form_holds]
  simp only [T4504,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c)) ∧ ¬(b ∈ᵥ c ∧ x ∈ᵥ b)))
  obtain ⟨a,u,v⟩ := tower_zero S
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨sing b,(v b ba).2,fun t => t.2 (self_s _),fun t => (v b ba).1 t.2⟩
  · exact h ⟨sing (sing (sing zero)),(v _ u).2,fun t => ba t.1,
      fun t => ba ((smem.mp t.1).symm ▸ u)⟩

def T4743 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,true⟩] [],.mk 0 [⟨1,0,false⟩] [.mk 0 [⟨1,3,true⟩] []]]]]
def R4743 : Ref := ⟨.emptySet,T4743⟩

theorem valid4743 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4743 := by
  let x : S := zero
  change T4743.holds x
  rw [←Block.form_holds]
  simp only [T4743,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c = b) ∧ ¬(b ∈ᵥ c ∧ ¬(b = x))))
  let c := sing x
  let d := pair x (sing c)
  have ne : c ≠ d := by
    intro e
    have m : sing c ∈ᵥ d := snd_p x (sing c)
    rw [←e] at m
    exact cycle (self_s _) m
  refine ⟨pair c d,?_⟩
  rintro ⟨b,v⟩
  by_cases e : b = c
  · subst b
    exact v ⟨d,snd_p _ _,fst_p _ _,ne.symm,fun t => (pmem.mp t.1).elim t.2 (apart c)⟩
  · exact v ⟨c,fst_p _ _,self_s _,Ne.symm e,fun t => t.2 (smem.mp t.1)⟩

def T4835 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩] [.mk 0 [⟨1,3,false⟩] []]]]]]
def R4835 : Ref := ⟨.emptySet,T4835⟩

theorem valid4835 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4835 := by
  let x : S := zero
  change T4835.holds x
  rw [←Block.form_holds]
  simp only [T4835,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ ¬(b ∈ᵥ x)))))
  let a := orbit x sing
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨sing b,next_in ba,start_in _ _,fun t => t.2 ⟨self_s _,empty _⟩⟩
  · exact h ⟨x,start_in _ _,start_in _ _,fun t => ba t.1⟩

def T4846 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨1,0,false⟩,⟨3,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨1,3,false⟩] []]]]]]
def R4846 : Ref := ⟨.emptySet,T4846⟩

theorem valid4846 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4846 := by
  let x : S := zero
  change T4846.holds x
  rw [←Block.form_holds]
  simp only [T4846,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, b ∈ᵥ c ∧ x ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(b ∈ᵥ x)))))
  let a := orbit x sing
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  exact h ⟨sing b,self_s _,start_in _ _,fun t => t.2 ⟨next_in t.1,empty _⟩⟩

def T11912 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] [.mk 0 [⟨3,0,false⟩,⟨3,1,false⟩] []]]]
def R11912 : Ref := ⟨.emptySet,T11912⟩

theorem valid11912 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R11912 := by
  let x : S := zero
  change T11912.holds x
  rw [←Block.form_holds]
  simp only [T11912,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ b ∈ᵥ c ∧ ¬(x ∈ᵥ c ∧ x ∈ᵥ b)))
  refine ⟨orbit x sing,start_in _ _,?_⟩
  rintro ⟨b,ba,v⟩
  exact v ⟨sing b,next_in ba,self_s _,fun t => ir b (smem.mp t.1 ▸ t.2)⟩

def refsF : List Ref := [R196,R572,R573,R574,R587,R590,R626,R977,R994,R1061,R1492,R3207,R3243,R3546,R4504,R4743,R4835,R4846,R11912]
theorem refsF_checked {S : Type u} [Frame S] [Images S] [Unions S] :
    ∀ r ∈ refsF, Ref.Valid S r := by
  unfold refsF
  refine List.forall_mem_cons.mpr ⟨valid196,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid572,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid573,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid574,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid587,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid590,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid626,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid977,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid994,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1061,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1492,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3207,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3243,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3546,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4504,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4743,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4835,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4846,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid11912,?_⟩
  simp

end Rayo.Proofs
