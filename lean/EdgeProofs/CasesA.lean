import Rayo.Edge.Helpers

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples Rayo.Edge Rayo.Edge.Help
namespace Rayo.BoundaryProofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def B660 : Block := .mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨1,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨2,1,false⟩] []]]]
def E660 : Example := ⟨.trueOnOrdinals,B660⟩

theorem proof660 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E660 := by
  change ∀ n : Nat, B660.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B660,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(a ∈ᵥ x) ∧ ¬(∃ b, ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(b ∈ᵥ d)))
  obtain ⟨u,v,ne,xu,xv⟩ := two_links (S := S) (n+1)
  let a := pair (sing u) (sing v)
  refine ⟨a,no_four xu (self_s _) (fst_p _ _),?_⟩
  rintro ⟨b,h⟩
  by_cases z : b = u
  · exact h ⟨sing v,v,self_s _,snd_p _ _,xv,fun m => ne (z.symm.trans (smem.mp m))⟩
  · exact h ⟨sing u,u,self_s _,fst_p _ _,xu,fun m => z (smem.mp m)⟩

def B770 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨0,3,false⟩,⟨4,2,false⟩] []]]]
def E770 : Example := ⟨.trueOnOrdinals,B770⟩

theorem proof770 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E770 := by
  change ∀ n : Nat, B770.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B770,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ x ∈ᵥ b)))
  refine ⟨num 2,?_⟩
  rintro ⟨b,b2,h⟩
  by_cases xb : x ∈ᵥ b
  · exact h ⟨x,num 2,Boundary.two n,xb,fun u => ir _ u.1⟩
  have b0 : b ≠ zero := fun e => b2 (e.symm ▸ mem0 1)
  have b1 : b ≠ sing zero := fun e => b2 (e.symm ▸ mem1 0)
  obtain ⟨d,c,db,cd⟩ := chain1 b0 b1
  exact h ⟨d,c,cd,db,fun u => xb u.2⟩

def B1401 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,1,false⟩] [.mk 0 [⟨0,1,false⟩] [.mk 2 [⟨0,2,false⟩,⟨1,3,false⟩,⟨2,1,false⟩] []]]]]
def E1401 : Example := ⟨.trueOnOrdinals,B1401⟩

theorem proof1401 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1401 := by
  change ∀ n : Nat, B1401.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1401,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(x ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d c, c ∈ᵥ b ∧ d ∈ᵥ a ∧ b ∈ᵥ d))))
  let a := orbit x sing
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  apply h
  refine ⟨start_in _ _,?_⟩
  rintro ⟨ba,z⟩
  have nzb : b ≠ zero := by
    rcases in_orbit ba with e|⟨t,e⟩
    · rw [e];exact nz (n+1)
    · rw [e];exact ne_iff_mem.mpr ⟨_,self_s _⟩
  obtain ⟨c,cb⟩ := ne_iff_mem.mp nzb
  exact z ⟨sing b,c,cb,next_in ba,self_s _⟩

def B4413 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩,⟨4,1,false⟩] []]]]]
def E4413 : Example := ⟨.trueOnOrdinals,B4413⟩

theorem proof4413 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4413 := by
  change ∀ n : Nat, B4413.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4413,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, ¬(∃ c, ¬(a ∈ᵥ b ∧ ¬(c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ c ∈ᵥ d ∧ x ∈ᵥ c))))
  obtain ⟨b,_,ini,u⟩ := containing x
  refine ⟨b,sing x,?_⟩
  rintro ⟨c,h⟩
  exact h ⟨ini,fun ⟨cb,v⟩ => v ⟨pair c x,(u c cb).2,fst_p _ _,(u c cb).1⟩⟩

def B4433 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨3,1,false⟩] [.mk 0 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨3,1,false⟩] []]]]]
def E4433 : Example := ⟨.trueOnOrdinals,B4433⟩

theorem proof4433 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4433 := by
  change ∀ n : Nat, B4433.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4433,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, ¬(∃ c, ¬(x ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ a ∧ c ∈ᵥ d ∧ b ∈ᵥ c))))
  let a := orbit x (fun t => pair t zero)
  have z (c) (ca : c ∈ᵥ a) : zero ∈ᵥ c := by
    rcases in_orbit ca with e|⟨d,e⟩
    · rw [e];exact mem0 _
    · rw [e];exact snd_p _ _
  refine ⟨zero,a,?_⟩
  rintro ⟨c,h⟩
  exact h ⟨start_in _ _,fun ⟨ca,v⟩ => v ⟨pair c zero,next_in ca,fst_p _ _,z c ca⟩⟩

def B3529 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩,⟨4,2,false⟩] [.mk 0 [⟨0,3,true⟩] []]]]
def E3529 : Example := ⟨.falseOnOrdinals,B3529⟩

theorem proof3529 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3529 := by
  change ∀ n : Nat, ¬B3529.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3529,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(c ∈ᵥ a) ∧ ¬(∃ d, d ∈ᵥ c ∧ a ∈ᵥ b ∧ x ∈ᵥ a ∧ ¬(d = b))))
  rintro ⟨b,a,h⟩
  by_cases ab : a ∈ᵥ b
  · exact h ⟨sing b,noSingleCycle ab,fun ⟨_,ds,_,_,ne⟩ => ne (smem.mp ds)⟩
  · exact h ⟨a,ir _,fun ⟨_,_,m,_⟩ => ab m⟩

def B3531 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩,⟨4,3,false⟩] [.mk 0 [⟨0,3,true⟩] []]]]
def E3531 : Example := ⟨.falseOnOrdinals,B3531⟩

theorem proof3531 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3531 := by
  change ∀ n : Nat, ¬B3531.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3531,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(c ∈ᵥ a) ∧ ¬(∃ d, d ∈ᵥ c ∧ a ∈ᵥ b ∧ x ∈ᵥ b ∧ ¬(d = b))))
  rintro ⟨b,a,h⟩
  by_cases ab : a ∈ᵥ b
  · exact h ⟨sing b,noSingleCycle ab,fun ⟨_,ds,_,_,ne⟩ => ne (smem.mp ds)⟩
  · exact h ⟨a,ir _,fun ⟨_,_,m,_⟩ => ab m⟩

def B3639 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def E3639 : Example := ⟨.falseOnOrdinals,B3639⟩

theorem proof3639 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3639 := by
  change ∀ n : Nat, ¬B3639.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3639,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ d ∧ x ∈ᵥ d ∧ ¬(d ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  exact h ⟨erase b a,by simp,fun ⟨d,db,ad,_,z⟩ =>
    z (erased.mpr ⟨db,(ne_of_mem ad).symm⟩)⟩

def B3641 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩,⟨4,2,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def E3641 : Example := ⟨.falseOnOrdinals,B3641⟩

theorem proof3641 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3641 := by
  change ∀ n : Nat, ¬B3641.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3641,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ d ∧ x ∈ᵥ a ∧ ¬(d ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  exact h ⟨erase b a,by simp,fun ⟨d,db,ad,_,z⟩ =>
    z (erased.mpr ⟨db,(ne_of_mem ad).symm⟩)⟩

def B3643 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩,⟨4,3,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def E3643 : Example := ⟨.falseOnOrdinals,B3643⟩

theorem proof3643 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3643 := by
  change ∀ n : Nat, ¬B3643.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3643,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ d ∧ x ∈ᵥ b ∧ ¬(d ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  exact h ⟨erase b a,by simp,fun ⟨d,db,ad,_,z⟩ =>
    z (erased.mpr ⟨db,(ne_of_mem ad).symm⟩)⟩

def B3648 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,4,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def E3648 : Example := ⟨.falseOnOrdinals,B3648⟩

theorem proof3648 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3648 := by
  change ∀ n : Nat, ¬B3648.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3648,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ x ∧ x ∈ᵥ d ∧ ¬(d ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  exact h ⟨erase b a,by simp,fun ⟨d,db,ax,xd,z⟩ =>
    z (erased.mpr ⟨db,(path_ne (.tail (.single ax) xd)).symm⟩)⟩

def B3710 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨3,4,false⟩] [.mk 0 [⟨0,4,true⟩] []]]]
def E3710 : Example := ⟨.falseOnOrdinals,B3710⟩

theorem proof3710 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3710 := by
  change ∀ n : Nat, ¬B3710.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3710,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(c ∈ᵥ a ∧ a ∈ᵥ b) ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ x ∧ ¬(d = x))))
  rintro ⟨b,a,h⟩
  by_cases bx : b ∈ᵥ x
  · exact h ⟨sing x,fun ⟨sa,ab⟩ => no_four (self_s _) sa ab bx,
      fun ⟨_,ds,_,z⟩ => z (smem.mp ds)⟩
  · exact h ⟨a,fun u => ir _ u.1,fun ⟨_,_,m,_⟩ => bx m⟩

def B3751 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨2,3,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩] [.mk 0 [⟨0,4,true⟩] []]]]
def E3751 : Example := ⟨.falseOnOrdinals,B3751⟩

theorem proof3751 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3751 := by
  change ∀ n : Nat, ¬B3751.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3751,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(c ∈ᵥ a ∧ b ∈ᵥ x) ∧ ¬(∃ d, d ∈ᵥ c ∧ a ∈ᵥ b ∧ ¬(d = x))))
  rintro ⟨b,a,h⟩
  by_cases ab : a ∈ᵥ b
  · exact h ⟨sing x,fun ⟨sa,bx⟩ => no_four (self_s _) sa ab bx,
      fun ⟨_,ds,_,z⟩ => z (smem.mp ds)⟩
  · exact h ⟨a,fun u => ir _ u.1,fun ⟨_,_,m,_⟩ => ab m⟩

def B3760 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨2,3,true⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩] [.mk 0 [⟨0,3,true⟩] []]]]
def E3760 : Example := ⟨.falseOnOrdinals,B3760⟩

theorem proof3760 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3760 := by
  change ∀ n : Nat, ¬B3760.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3760,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(c ∈ᵥ a ∧ b = x) ∧ ¬(∃ d, d ∈ᵥ c ∧ a ∈ᵥ b ∧ ¬(d = b))))
  rintro ⟨b,a,h⟩
  by_cases ab : a ∈ᵥ b
  · exact h ⟨sing b,fun u => noSingleCycle ab u.1,fun ⟨_,ds,_,z⟩ => z (smem.mp ds)⟩
  · exact h ⟨a,fun u => ir _ u.1,fun ⟨_,_,m,_⟩ => ab m⟩

def B3772 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨3,1,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩] [.mk 0 [⟨0,3,true⟩] []]]]
def E3772 : Example := ⟨.falseOnOrdinals,B3772⟩

theorem proof3772 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3772 := by
  change ∀ n : Nat, ¬B3772.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3772,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(c ∈ᵥ a ∧ x ∈ᵥ a) ∧ ¬(∃ d, d ∈ᵥ c ∧ a ∈ᵥ b ∧ ¬(d = b))))
  rintro ⟨b,a,h⟩
  by_cases ab : a ∈ᵥ b
  · exact h ⟨sing b,fun u => noSingleCycle ab u.1,fun ⟨_,ds,_,z⟩ => z (smem.mp ds)⟩
  · exact h ⟨a,fun u => ir _ u.1,fun ⟨_,_,m,_⟩ => ab m⟩

def B3786 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨3,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩] [.mk 0 [⟨0,3,true⟩] []]]]
def E3786 : Example := ⟨.falseOnOrdinals,B3786⟩

theorem proof3786 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3786 := by
  change ∀ n : Nat, ¬B3786.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3786,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(c ∈ᵥ a ∧ x ∈ᵥ b) ∧ ¬(∃ d, d ∈ᵥ c ∧ a ∈ᵥ b ∧ ¬(d = b))))
  rintro ⟨b,a,h⟩
  by_cases ab : a ∈ᵥ b
  · exact h ⟨sing b,fun u => noSingleCycle ab u.1,fun ⟨_,ds,_,z⟩ => z (smem.mp ds)⟩
  · exact h ⟨a,fun u => ir _ u.1,fun ⟨_,_,m,_⟩ => ab m⟩

def B3761 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨2,3,true⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩] [.mk 0 [⟨0,4,true⟩] []]]]
def E3761 : Example := ⟨.falseOnOrdinals,B3761⟩

theorem proof3761 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3761 := by
  change ∀ n : Nat, ¬B3761.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3761,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(c ∈ᵥ a ∧ b = x) ∧ ¬(∃ d, d ∈ᵥ c ∧ a ∈ᵥ b ∧ ¬(d = x))))
  rintro ⟨b,a,h⟩
  by_cases ab : a ∈ᵥ b
  · exact h ⟨sing x,fun ⟨sx,e⟩ => noSingleCycle ab (by rwa [e]),fun ⟨_,ds,_,z⟩ => z (smem.mp ds)⟩
  · exact h ⟨a,fun u => ir _ u.1,fun ⟨_,_,m,_⟩ => ab m⟩

def B3872 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩,⟨1,3,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def E3872 : Example := ⟨.falseOnOrdinals,B3872⟩

theorem proof3872 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3872 := by
  change ∀ n : Nat, ¬B3872.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3872,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ c ∧ a ∈ᵥ x) ∧ ¬(∃ d, d ∈ᵥ b ∧ x ∈ᵥ d ∧ ¬(d ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  by_cases ax : a ∈ᵥ x
  · exact h ⟨erase b a,fun t => (erased.mp t.1).2 rfl,fun ⟨_,db,xd,z⟩ =>
      z (erased.mpr ⟨db,(path_ne (.tail (.single ax) xd)).symm⟩)⟩
  · exact h ⟨b,fun t => ax t.2,fun ⟨_,db,_,z⟩ => z db⟩

def B3881 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩,⟨2,3,true⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def E3881 : Example := ⟨.falseOnOrdinals,B3881⟩

theorem proof3881 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3881 := by
  change ∀ n : Nat, ¬B3881.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3881,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ c ∧ b = x) ∧ ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ d ∧ ¬(d ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  exact h ⟨erase b a,fun t => (erased.mp t.1).2 rfl,fun ⟨_,db,ad,z⟩ =>
    z (erased.mpr ⟨db,(ne_of_mem ad).symm⟩)⟩

def B3887 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩,⟨3,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def E3887 : Example := ⟨.falseOnOrdinals,B3887⟩

theorem proof3887 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3887 := by
  change ∀ n : Nat, ¬B3887.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3887,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ c ∧ x ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ d ∧ ¬(d ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  exact h ⟨erase b a,fun t => (erased.mp t.1).2 rfl,fun ⟨_,db,ad,z⟩ =>
    z (erased.mpr ⟨db,(ne_of_mem ad).symm⟩)⟩

def B3901 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩,⟨3,1,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def E3901 : Example := ⟨.falseOnOrdinals,B3901⟩

theorem proof3901 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3901 := by
  change ∀ n : Nat, ¬B3901.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3901,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ c ∧ x ∈ᵥ a) ∧ ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ d ∧ ¬(d ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  exact h ⟨erase b a,fun t => (erased.mp t.1).2 rfl,fun ⟨_,db,ad,z⟩ =>
    z (erased.mpr ⟨db,(ne_of_mem ad).symm⟩)⟩

def B3918 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩,⟨3,2,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def E3918 : Example := ⟨.falseOnOrdinals,B3918⟩

theorem proof3918 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3918 := by
  change ∀ n : Nat, ¬B3918.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3918,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ c ∧ x ∈ᵥ b) ∧ ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ d ∧ ¬(d ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  exact h ⟨erase b a,fun t => (erased.mp t.1).2 rfl,fun ⟨_,db,ad,z⟩ =>
    z (erased.mpr ⟨db,(ne_of_mem ad).symm⟩)⟩

def B3968 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨3,0,false⟩,⟨3,1,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def E3968 : Example := ⟨.falseOnOrdinals,B3968⟩

theorem proof3968 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3968 := by
  change ∀ n : Nat, ¬B3968.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3968,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(x ∈ᵥ c ∧ x ∈ᵥ a) ∧ ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ d ∧ ¬(d ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  by_cases xa : x ∈ᵥ a
  · exact h ⟨erase b x,fun t => (erased.mp t.1).2 rfl,fun ⟨_,db,ad,z⟩ =>
      z (erased.mpr ⟨db,(path_ne (.tail (.single xa) ad)).symm⟩)⟩
  · exact h ⟨b,fun t => xa t.2,fun ⟨_,db,_,z⟩ => z db⟩

def refsA : List Example := [E660,E770,E1401,E4413,E4433,E3529,E3531,E3639,E3641,E3643,E3648,E3710,E3751,E3760,E3772,E3786,E3761,E3872,E3881,E3887,E3901,E3918,E3968]
theorem refsA_checked {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] :
    ∀ e ∈ refsA, Example.Valid S e := by
  unfold refsA
  refine List.forall_mem_cons.mpr ⟨proof660,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof770,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1401,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4413,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4433,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3529,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3531,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3639,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3641,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3643,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3648,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3710,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3751,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3760,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3772,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3786,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3761,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3872,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3881,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3887,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3901,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3918,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3968,?_⟩
  simp

end Rayo.BoundaryProofs
