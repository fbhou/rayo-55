import Rayo.Edge.Helpers

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples Rayo.Edge Rayo.Edge.Help
namespace Rayo.BoundaryProofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def B5041 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,4,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨4,1,false⟩] []]]]]
def E5041 : Example := ⟨.trueOnOrdinals,B5041⟩

theorem proof5041 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E5041 := by
  change ∀ n : Nat, B5041.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B5041,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ b ∈ᵥ x ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ d ∧ x ∈ᵥ c))))
  obtain ⟨a,_,ini,u⟩ := containing x
  refine ⟨zero,a,?_⟩
  rintro ⟨c,v⟩
  by_cases ca : c ∈ᵥ a
  · exact v ⟨pair c x,(u c ca).2,mem0 _,fun z => z.2 ⟨fst_p _ _,(u c ca).1⟩⟩
  · exact v ⟨sing x,ini,mem0 _,fun z => ca z.1⟩

def B5150 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨4,3,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨3,1,false⟩] []]]]]
def E5150 : Example := ⟨.trueOnOrdinals,B5150⟩

theorem proof5150 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E5150 := by
  change ∀ n : Nat, B5150.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B5150,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ x ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ d ∧ b ∈ᵥ c))))
  let b := sing x
  obtain ⟨a,_,ini,u⟩ := containing b
  refine ⟨b,a,?_⟩
  rintro ⟨c,v⟩
  by_cases ca : c ∈ᵥ a
  · exact v ⟨pair c b,(u c ca).2,self_s _,fun z => z.2 ⟨fst_p _ _,(u c ca).1⟩⟩
  · exact v ⟨sing b,ini,self_s _,fun z => ca z.1⟩

def B4060 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,2,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,3,false⟩,⟨2,4,true⟩] []]]
def E4060 : Example := ⟨.falseOnOrdinals,B4060⟩

theorem proof4060 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4060 := by
  change ∀ n : Nat, ¬B4060.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4060,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ b ∧ ¬(c ∈ᵥ b)) ∧ ¬(∃ d, d ∈ᵥ c ∧ d ∈ᵥ b ∧ a = x)))
  rintro ⟨b,a,h⟩
  by_cases m : a ∈ᵥ b
  · obtain ⟨c,cb,k⟩ := min_disjoint m
    exact h ⟨c,fun t => t.2 cb,fun ⟨_,dc,db,_⟩ => k _ dc db⟩
  · exact h ⟨zero,fun t => m t.1,fun ⟨_,dz,_⟩ => empty _ dz⟩

def B4061 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,2,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,3,false⟩,⟨4,0,false⟩] []]]
def E4061 : Example := ⟨.falseOnOrdinals,B4061⟩

theorem proof4061 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4061 := by
  change ∀ n : Nat, ¬B4061.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4061,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ b ∧ ¬(c ∈ᵥ b)) ∧ ¬(∃ d, d ∈ᵥ c ∧ d ∈ᵥ b ∧ x ∈ᵥ d)))
  rintro ⟨b,a,h⟩
  by_cases m : a ∈ᵥ b
  · obtain ⟨c,cb,k⟩ := min_disjoint m
    exact h ⟨c,fun t => t.2 cb,fun ⟨_,dc,db,_⟩ => k _ dc db⟩
  · exact h ⟨zero,fun t => m t.1,fun ⟨_,dz,_⟩ => empty _ dz⟩

def B4062 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,2,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,3,false⟩,⟨4,1,false⟩] []]]
def E4062 : Example := ⟨.falseOnOrdinals,B4062⟩

theorem proof4062 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4062 := by
  change ∀ n : Nat, ¬B4062.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4062,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ b ∧ ¬(c ∈ᵥ b)) ∧ ¬(∃ d, d ∈ᵥ c ∧ d ∈ᵥ b ∧ x ∈ᵥ c)))
  rintro ⟨b,a,h⟩
  by_cases m : a ∈ᵥ b
  · obtain ⟨c,cb,k⟩ := min_disjoint m
    exact h ⟨c,fun t => t.2 cb,fun ⟨_,dc,db,_⟩ => k _ dc db⟩
  · exact h ⟨zero,fun t => m t.1,fun ⟨_,dz,_⟩ => empty _ dz⟩

def B4063 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,2,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,3,false⟩,⟨4,2,false⟩] []]]
def E4063 : Example := ⟨.falseOnOrdinals,B4063⟩

theorem proof4063 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4063 := by
  change ∀ n : Nat, ¬B4063.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4063,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ b ∧ ¬(c ∈ᵥ b)) ∧ ¬(∃ d, d ∈ᵥ c ∧ d ∈ᵥ b ∧ x ∈ᵥ a)))
  rintro ⟨b,a,h⟩
  by_cases m : a ∈ᵥ b
  · obtain ⟨c,cb,k⟩ := min_disjoint m
    exact h ⟨c,fun t => t.2 cb,fun ⟨_,dc,db,_⟩ => k _ dc db⟩
  · exact h ⟨zero,fun t => m t.1,fun ⟨_,dz,_⟩ => empty _ dz⟩

def B4064 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,2,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,3,false⟩,⟨4,3,false⟩] []]]
def E4064 : Example := ⟨.falseOnOrdinals,B4064⟩

theorem proof4064 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4064 := by
  change ∀ n : Nat, ¬B4064.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4064,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ b ∧ ¬(c ∈ᵥ b)) ∧ ¬(∃ d, d ∈ᵥ c ∧ d ∈ᵥ b ∧ x ∈ᵥ b)))
  rintro ⟨b,a,h⟩
  by_cases m : a ∈ᵥ b
  · obtain ⟨c,cb,k⟩ := min_disjoint m
    exact h ⟨c,fun t => t.2 cb,fun ⟨_,dc,db,_⟩ => k _ dc db⟩
  · exact h ⟨zero,fun t => m t.1,fun ⟨_,dz,_⟩ => empty _ dz⟩

def B4278 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,2,false⟩,⟨3,1,false⟩] [.mk 0 [⟨0,2,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,3,false⟩] []]]
def E4278 : Example := ⟨.falseOnOrdinals,B4278⟩

theorem proof4278 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4278 := by
  change ∀ n : Nat, ¬B4278.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4278,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ b ∧ x ∈ᵥ a ∧ ¬(c ∈ᵥ b)) ∧ ¬(∃ d, d ∈ᵥ c ∧ d ∈ᵥ b)))
  rintro ⟨b,a,h⟩
  by_cases m : a ∈ᵥ b
  · obtain ⟨c,cb,k⟩ := min_disjoint m
    exact h ⟨c,fun t => t.2.2 cb,fun ⟨_,dc,db⟩ => k _ dc db⟩
  · exact h ⟨zero,fun t => m t.1,fun ⟨_,dz,_⟩ => empty _ dz⟩

def refsB : List Example := [E5041,E5150,E4060,E4061,E4062,E4063,E4064,E4278]
theorem refsB_checked {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] :
    ∀ e ∈ refsB, Example.Valid S e := by
  unfold refsB
  refine List.forall_mem_cons.mpr ⟨proof5041,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof5150,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4060,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4061,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4062,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4063,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4064,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4278,?_⟩
  simp

end Rayo.BoundaryProofs
