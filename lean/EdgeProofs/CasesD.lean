import Rayo.Edge.Helpers

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples Rayo.Edge Rayo.Edge.Help
namespace Rayo.BoundaryProofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def B2164 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,3,false⟩,⟨1,4,false⟩] [.mk 0 [⟨2,3,false⟩] [.mk 0 [⟨2,0,false⟩,⟨4,2,false⟩] []]]]]
def E2164 : Example := ⟨.trueOnOrdinals,B2164⟩

theorem proof2164 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2164 := by
  change ∀ n : Nat, B2164.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2164,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ a ∧ d ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ x ∈ᵥ b))))
  obtain ⟨a,_,ini,u⟩ := containing x
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨zero,pair b x,(u b ba).2,mem0 _,fun t => t.2 ⟨fst_p _ _,(u b ba).1⟩⟩
  · exact h ⟨zero,sing x,ini,mem0 _,fun t => ba t.1⟩

def B2235 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,3,false⟩,⟨4,1,false⟩] [.mk 0 [⟨2,3,false⟩] [.mk 0 [⟨1,2,false⟩,⟨2,0,false⟩] []]]]]
def E2235 : Example := ⟨.trueOnOrdinals,B2235⟩

theorem proof2235 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2235 := by
  change ∀ n : Nat, B2235.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2235,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ a ∧ x ∈ᵥ d ∧ ¬(b ∈ᵥ a ∧ ¬(d ∈ᵥ b ∧ b ∈ᵥ c))))
  obtain ⟨a,_,ini,u⟩ := containing (sing x)
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨sing x,pair b (sing x),(u b ba).2,self_s _,fun t => t.2 ⟨(u b ba).1,fst_p _ _⟩⟩
  · exact h ⟨sing x,sing (sing x),ini,self_s _,fun t => ba t.1⟩

def B2334 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨1,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨2,3,false⟩] [.mk 0 [⟨0,2,true⟩] []]]]]
def E2334 : Example := ⟨.trueOnOrdinals,B2334⟩

theorem proof2334 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2334 := by
  change ∀ n : Nat, B2334.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2334,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(b ∈ᵥ a ∧ ¬(c = b))))
  obtain ⟨a,_,ini,u⟩ := containing x
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨pair b x,b,fst_p _ _,(u b ba).2,(u b ba).1,fun t => t.2 rfl⟩
  · exact h ⟨pair (sing x) x,sing x,fst_p _ _,(u _ ini).2,self_s _,fun t => ba t.1⟩

def B4446 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,1,false⟩,⟨4,0,false⟩] [.mk 0 [⟨2,0,false⟩,⟨3,0,false⟩] []]]]]
def E4446 : Example := ⟨.falseOnOrdinals,B4446⟩

theorem proof4446 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4446 := by
  change ∀ n : Nat, ¬B4446.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4446,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ c ∧ x ∈ᵥ d ∧ ¬(a ∈ᵥ d ∧ b ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  refine h ⟨sing (sing x),?_⟩
  rintro ⟨ab,t⟩
  exact t ⟨sing x,self_s _,self_s _,fun ⟨ax,bx⟩ =>
    ne_of_mem ab ((smem.mp ax).trans (smem.mp bx).symm)⟩

def B4457 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,3,false⟩] [.mk 1 [⟨0,1,false⟩,⟨3,0,false⟩] [.mk 0 [⟨2,0,false⟩,⟨4,0,false⟩] []]]]]
def E4457 : Example := ⟨.falseOnOrdinals,B4457⟩

theorem proof4457 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4457 := by
  change ∀ n : Nat, ¬B4457.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4457,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ x ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ d ∧ ¬(a ∈ᵥ d ∧ x ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  refine h ⟨sing (sing b),?_⟩
  rintro ⟨ax,t⟩
  exact t ⟨sing b,self_s _,self_s _,fun ⟨ab,xb⟩ =>
    ne_of_mem ax ((smem.mp ab).trans (smem.mp xb).symm)⟩

def B4458 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,3,false⟩] [.mk 1 [⟨0,1,false⟩,⟨3,0,false⟩] [.mk 0 [⟨2,0,false⟩,⟨4,3,false⟩] []]]]]
def E4458 : Example := ⟨.falseOnOrdinals,B4458⟩

theorem proof4458 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4458 := by
  change ∀ n : Nat, ¬B4458.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4458,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ x ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ d ∧ ¬(a ∈ᵥ d ∧ x ∈ᵥ b)))))
  rintro ⟨b,a,h⟩
  refine h ⟨sing (sing b),?_⟩
  rintro ⟨ax,t⟩
  exact t ⟨sing b,self_s _,self_s _,fun ⟨ab,xb⟩ =>
    cycle xb (show b ∈ᵥ x from smem.mp ab ▸ ax)⟩

def B4479 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨3,1,false⟩] [.mk 1 [⟨0,1,false⟩,⟨3,0,false⟩] [.mk 0 [⟨2,0,false⟩,⟨4,0,false⟩] []]]]]
def E4479 : Example := ⟨.falseOnOrdinals,B4479⟩

theorem proof4479 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4479 := by
  change ∀ n : Nat, ¬B4479.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4479,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(x ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ d ∧ ¬(a ∈ᵥ d ∧ x ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  refine h ⟨sing (sing b),?_⟩
  rintro ⟨xa,t⟩
  exact t ⟨sing b,self_s _,self_s _,fun ⟨ab,xb⟩ =>
    ne_of_mem xa ((smem.mp xb).trans (smem.mp ab).symm)⟩

def B4488 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,3,false⟩] [.mk 1 [⟨0,1,false⟩,⟨3,1,false⟩,⟨4,0,false⟩] [.mk 0 [⟨2,0,false⟩] []]]]]
def E4488 : Example := ⟨.falseOnOrdinals,B4488⟩

theorem proof4488 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4488 := by
  change ∀ n : Nat, ¬B4488.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4488,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ x ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ c ∧ x ∈ᵥ d ∧ ¬(a ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  refine h ⟨pair b (sing x),?_⟩
  rintro ⟨ax,t⟩
  exact t ⟨sing x,snd_p _ _,fst_p _ _,self_s _,fun v => ne_of_mem ax (smem.mp v)⟩

def B5354 : Block := .mk 2 [] [.mk 1 [⟨1,0,false⟩] [.mk 0 [⟨3,2,false⟩] [.mk 1 [⟨0,1,false⟩,⟨3,0,false⟩] [.mk 0 [⟨4,0,false⟩] []]]]]
def E5354 : Example := ⟨.falseOnOrdinals,B5354⟩

theorem proof5354 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E5354 := by
  change ∀ n : Nat, ¬B5354.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B5354,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, a ∈ᵥ c ∧ ¬(x ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ d ∧ ¬(x ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  refine h ⟨pair a (sing b),fst_p _ _,?_⟩
  rintro ⟨xb,t⟩
  exact t ⟨sing b,snd_p _ _,self_s _,fun v => ne_of_mem xb (smem.mp v)⟩

def B5355 : Block := .mk 2 [] [.mk 1 [⟨3,0,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,1,false⟩,⟨3,0,false⟩] [.mk 0 [⟨2,0,false⟩] []]]]]
def E5355 : Example := ⟨.falseOnOrdinals,B5355⟩

theorem proof5355 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E5355 := by
  change ∀ n : Nat, ¬B5355.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B5355,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, x ∈ᵥ c ∧ ¬(a ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ d ∧ ¬(a ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  refine h ⟨pair x (sing b),fst_p _ _,?_⟩
  rintro ⟨ab,t⟩
  exact t ⟨sing b,snd_p _ _,self_s _,fun v => ne_of_mem ab (smem.mp v)⟩

def B5704 : Block := .mk 2 [] [.mk 2 [⟨0,1,false⟩,⟨4,0,false⟩] [.mk 0 [⟨2,1,false⟩] [],.mk 0 [⟨2,3,false⟩] [.mk 0 [⟨3,1,false⟩] []]]]
def E5704 : Example := ⟨.falseOnOrdinals,B5704⟩

theorem proof5704 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E5704 := by
  change ∀ n : Nat, ¬B5704.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B5704,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ d c, c ∈ᵥ d ∧ x ∈ᵥ c ∧ ¬(a ∈ᵥ d) ∧ ¬(a ∈ᵥ b ∧ ¬(b ∈ᵥ d))))
  rintro ⟨b,a,h⟩
  obtain ⟨u,v,uv,xu,xv⟩ := two_links (S := S) (n+1)
  obtain ⟨c,hc,ac⟩ := avoid_one uv a
  have xc : x ∈ᵥ c := hc.elim (fun e => e.symm ▸ xu) (fun e => e.symm ▸ xv)
  by_cases m : a ∈ᵥ b
  · exact h ⟨pair c b,c,fst_p _ _,xc,fun t => (pmem.mp t).elim ac (ne_of_mem m),
      fun t => t.2 (snd_p _ _)⟩
  · exact h ⟨sing c,c,self_s _,xc,fun t => ac (smem.mp t),fun t => m t.1⟩

def B5705 : Block := .mk 2 [] [.mk 2 [⟨0,1,false⟩,⟨4,0,false⟩] [.mk 0 [⟨2,1,false⟩] [],.mk 0 [⟨3,2,false⟩] [.mk 0 [⟨3,1,false⟩] []]]]
def E5705 : Example := ⟨.falseOnOrdinals,B5705⟩

theorem proof5705 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E5705 := by
  change ∀ n : Nat, ¬B5705.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B5705,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ d c, c ∈ᵥ d ∧ x ∈ᵥ c ∧ ¬(a ∈ᵥ d) ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ d))))
  rintro ⟨b,a,h⟩
  obtain ⟨u,v,uv,xu,xv⟩ := two_links (S := S) (n+1)
  obtain ⟨c,hc,ac⟩ := avoid_one uv a
  have xc : x ∈ᵥ c := hc.elim (fun e => e.symm ▸ xu) (fun e => e.symm ▸ xv)
  by_cases m : b ∈ᵥ a
  · exact h ⟨pair c b,c,fst_p _ _,xc,fun t => (pmem.mp t).elim ac (ne_of_mem m).symm,
      fun t => t.2 (snd_p _ _)⟩
  · exact h ⟨sing c,c,self_s _,xc,fun t => ac (smem.mp t),fun t => m t.1⟩

def refsD : List Example := [E2164,E2235,E2334,E4446,E4457,E4458,E4479,E4488,E5354,E5355,E5704,E5705]
theorem refsD_checked {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] :
    ∀ e ∈ refsD, Example.Valid S e := by
  unfold refsD
  refine List.forall_mem_cons.mpr ⟨proof2164,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2235,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2334,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4446,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4457,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4458,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4479,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4488,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof5354,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof5355,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof5704,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof5705,?_⟩
  simp

end Rayo.BoundaryProofs
