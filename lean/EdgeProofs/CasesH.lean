import Rayo.Edge.Helpers

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples Rayo.Edge Rayo.Edge.Help
namespace Rayo.BoundaryProofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def B711 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨4,1,false⟩] []]]]
def E711 : Example := ⟨.falseOnOrdinals,B711⟩

theorem proof711 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E711 := by
  change ∀ n : Nat, ¬B711.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B711,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ c ∈ᵥ d ∧ x ∈ᵥ c))))
  rintro ⟨a,h⟩
  obtain ⟨b,ba,_,u⟩ := avoid_upward x a
  exact h ⟨b,ba,fun ⟨c,cb,z⟩ => z ⟨pair c x,(u c cb).1,fst_p _ _,(u c cb).2⟩⟩

def B718 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,true⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨4,1,false⟩] []]]]
def E718 : Example := ⟨.falseOnOrdinals,B718⟩

theorem proof718 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E718 := by
  change ∀ n : Nat, ¬B718.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B718,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b = a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ c ∈ᵥ d ∧ x ∈ᵥ c))))
  rintro ⟨a,h⟩
  obtain ⟨b,_,ne,u⟩ := avoid_upward x a
  exact h ⟨b,ne,fun ⟨c,cb,z⟩ => z ⟨pair c x,(u c cb).1,fst_p _ _,(u c cb).2⟩⟩

def B3104 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨0,4,true⟩] [.mk 0 [⟨1,3,false⟩,⟨2,3,false⟩] []]]]]
def E3104 : Example := ⟨.atZero,B3104⟩

theorem proof3104 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3104 := by
  let x : S := zero
  change B3104.holds x
  rw [←Block.form_holds]
  simp only [B3104,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(d = x ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ a))))
  refine ⟨pair x (sing x),?_⟩
  rintro ⟨c,b,bc,h⟩
  rcases pair_bound x c with u|⟨d,dc,ne⟩
  · rcases pmem.mp u with rfl|rfl
    · exact empty _ bc
    · have e := smem.mp bc
      subst b
      exact h ⟨x,self_s _,fun t => t.2 ⟨fst_p _ _,snd_p _ _⟩⟩
  · exact h ⟨d,dc,fun t => ne t.1⟩

def B3145 : Block := .mk 1 [] [.mk 2 [⟨3,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,true⟩] [.mk 0 [⟨0,3,false⟩,⟨1,3,false⟩] []]]]]
def E3145 : Example := ⟨.atZero,B3145⟩

theorem proof3145 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3145 := by
  let x : S := zero
  change B3145.holds x
  rw [←Block.form_holds]
  simp only [B3145,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ c b, x ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(d = c ∧ ¬(d ∈ᵥ a ∧ b ∈ᵥ a))))
  refine ⟨pair x (sing x),?_⟩
  rintro ⟨c,b,xb,h⟩
  by_cases e : c = x
  · subst c
    rcases pair_bound x b with u|⟨d,db,ne⟩
    · rcases pmem.mp u with rfl|rfl
      · exact empty _ xb
      · exact h ⟨x,self_s _,fun t => t.2 ⟨fst_p _ _,snd_p _ _⟩⟩
    · exact h ⟨d,db,fun t => ne t.1⟩
  · exact h ⟨x,xb,fun t => e t.1.symm⟩

def B1089 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨0,2,false⟩,⟨2,1,false⟩] [.mk 0 [⟨4,1,false⟩] []]]]
def E1089 : Example := ⟨.atZero,B1089⟩

theorem proof1089 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1089 := by
  let x : S := zero
  change B1089.holds x
  rw [←Block.form_holds]
  simp only [B1089,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ d c, c ∈ᵥ d ∧ c ∈ᵥ b ∧ b ∈ᵥ d ∧ ¬(x ∈ᵥ d)))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,ba,h⟩
  obtain ⟨c,cb,ne⟩ := (pair_bound x b).resolve_left ba
  have nb : b ≠ x := fun e => empty c (show c ∈ᵥ x from e ▸ cb)
  exact h ⟨pair c b,c,fst_p _ _,cb,snd_p _ _,fun t => (pmem.mp t).elim (Ne.symm ne) (Ne.symm nb)⟩

def B1090 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨0,2,false⟩,⟨3,1,false⟩] [.mk 0 [⟨4,1,false⟩] []]]]
def E1090 : Example := ⟨.atZero,B1090⟩

theorem proof1090 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1090 := by
  let x : S := zero
  change B1090.holds x
  rw [←Block.form_holds]
  simp only [B1090,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ d c, c ∈ᵥ d ∧ c ∈ᵥ b ∧ a ∈ᵥ d ∧ ¬(x ∈ᵥ d)))
  let a := pair zero (sing x)
  refine ⟨a,?_⟩
  rintro ⟨b,ba,h⟩
  obtain ⟨c,cb,ne⟩ := (pair_bound x b).resolve_left ba
  exact h ⟨pair c a,c,fst_p _ _,cb,snd_p _ _,fun t =>
    (pmem.mp t).elim (Ne.symm ne) (pair_distinct _).symm⟩

def B1365 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] []],.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨1,2,false⟩] []]]
def E1365 : Example := ⟨.atZero,B1365⟩

theorem proof1365 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1365 := by
  let x : S := zero
  change B1365.holds x
  rw [←Block.form_holds]
  simp only [B1365,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x)) ∧ ¬(∃ d, d ∈ᵥ a ∧ b ∈ᵥ d ∧ b ∈ᵥ a))
  let d := pair zero (sing x)
  refine ⟨succ d,?_⟩
  rintro ⟨b,u,h⟩
  have bd : b ∈ᵥ d := (pair_bound x b).resolve_right u
  exact h ⟨d,step _,bd,ins.mpr (.inr bd)⟩

def B1366 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] []],.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨3,0,false⟩] []]]
def E1366 : Example := ⟨.atZero,B1366⟩

theorem proof1366 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1366 := by
  let x : S := zero
  change B1366.holds x
  rw [←Block.form_holds]
  simp only [B1366,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x)) ∧ ¬(∃ d, d ∈ᵥ a ∧ b ∈ᵥ d ∧ x ∈ᵥ d))
  let d := pair zero (sing x)
  refine ⟨sing d,?_⟩
  rintro ⟨b,u,h⟩
  exact h ⟨d,self_s _,(pair_bound x b).resolve_right u,fst_p _ _⟩

def B3249 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] []],.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] []]]
def E3249 : Example := ⟨.atZero,B3249⟩

theorem proof3249 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3249 := by
  let x : S := zero
  change B3249.holds x
  rw [←Block.form_holds]
  simp only [B3249,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, x ∈ᵥ a ∧ ¬(∃ b, ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x)) ∧ ¬(∃ d, d ∈ᵥ a ∧ b ∈ᵥ d))
  let d := pair zero (sing x)
  refine ⟨pair x d,fst_p _ _,?_⟩
  rintro ⟨b,u,h⟩
  exact h ⟨d,snd_p _ _,(pair_bound x b).resolve_right u⟩

def B5780 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,4,true⟩] []]]]
def E5780 : Example := ⟨.atZero,B5780⟩

theorem proof5780 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E5780 := by
  let x : S := zero
  change B5780.holds x
  rw [←Block.form_holds]
  simp only [B5780,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, a ∈ᵥ b ∧ ¬(∃ c, ¬(c ∈ᵥ a ∧ c ∈ᵥ b) ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(d = x)))
  let a := pair zero (sing x)
  refine ⟨succ a,a,step _,?_⟩
  rintro ⟨c,u,h⟩
  have ca : c ∈ᵥ a := (pair_bound x c).resolve_right h
  exact u ⟨ca,ins.mpr (.inr ca)⟩

def B6108 : Block := .mk 2 [⟨0,1,false⟩,⟨2,0,false⟩] [.mk 1 [] [.mk 0 [⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,true⟩] []]]]
def E6108 : Example := ⟨.atZero,B6108⟩

theorem proof6108 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E6108 := by
  let x : S := zero
  change B6108.holds x
  rw [←Block.form_holds]
  simp only [B6108,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, a ∈ᵥ b ∧ x ∈ᵥ a ∧ ¬(∃ c, ¬(c ∈ᵥ b) ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(d = a)))
  let a := sing x
  refine ⟨add a (pair zero (sing a)),a,(Frame.insert_iff _ _ _).mpr (.inl rfl),self_s _,?_⟩
  rintro ⟨c,u,h⟩
  exact u ((Frame.insert_iff _ _ _).mpr (.inr ((pair_bound a c).resolve_right h)))

def B6113 : Block := .mk 2 [⟨2,0,false⟩,⟨2,1,false⟩] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] []]]]
def E6113 : Example := ⟨.atZero,B6113⟩

theorem proof6113 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E6113 := by
  let x : S := zero
  change B6113.holds x
  rw [←Block.form_holds]
  simp only [B6113,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, x ∈ᵥ a ∧ x ∈ᵥ b ∧ ¬(∃ c, ¬(c ∈ᵥ a) ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(d = b)))
  let b := sing x
  refine ⟨b,add x (pair zero (sing b)),(Frame.insert_iff _ _ _).mpr (.inl rfl),self_s _,?_⟩
  rintro ⟨c,u,h⟩
  exact u ((Frame.insert_iff _ _ _).mpr (.inr ((pair_bound b c).resolve_right h)))

def B777 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨0,3,true⟩,⟨4,1,false⟩] []]]]
def E777 : Example := ⟨.atOne,B777⟩

theorem proof777 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E777 := by
  let x : S := sing zero
  change B777.holds x
  rw [←Block.form_holds]
  simp only [B777,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ b ∧ ¬(c = a ∧ x ∈ᵥ d)))
  refine ⟨num 2,?_⟩
  rintro ⟨b,nb,h⟩
  obtain ⟨d,c,db,cd⟩ := chain1
    (show b ≠ zero from fun e => nb (e.symm ▸ mem0 1))
    (show b ≠ sing zero from fun e => nb (e.symm ▸ mem1 0))
  by_cases xd : x ∈ᵥ d
  · exact h ⟨d,x,xd,db,fun t => one_not_two t.1⟩
  · exact h ⟨d,c,cd,db,fun t => xd t.2⟩

def B788 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨0,4,true⟩,⟨3,1,false⟩] []]]]
def E788 : Example := ⟨.atOne,B788⟩

theorem proof788 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E788 := by
  let x : S := sing zero
  change B788.holds x
  rw [←Block.form_holds]
  simp only [B788,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ b ∧ ¬(c = x ∧ a ∈ᵥ d)))
  refine ⟨num 2,?_⟩
  rintro ⟨b,nb,h⟩
  obtain ⟨d,c,db,cd⟩ := chain1
    (show b ≠ zero from fun e => nb (e.symm ▸ mem0 1))
    (show b ≠ sing zero from fun e => nb (e.symm ▸ mem1 0))
  by_cases ad : num 2 ∈ᵥ d
  · exact h ⟨d,num 2,ad,db,fun t => one_not_two t.1.symm⟩
  · exact h ⟨d,c,cd,db,fun t => ad t.2⟩

def B806 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨1,3,true⟩,⟨4,2,false⟩] []]]]
def E806 : Example := ⟨.atOne,B806⟩

theorem proof806 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E806 := by
  let x : S := sing zero
  change B806.holds x
  rw [←Block.form_holds]
  simp only [B806,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ b ∧ ¬(d = a ∧ x ∈ᵥ b)))
  refine ⟨num 2,?_⟩
  rintro ⟨b,nb,h⟩
  by_cases xb : x ∈ᵥ b
  · exact h ⟨x,zero,self_s _,xb,fun t => one_not_two t.1⟩
  obtain ⟨d,c,db,cd⟩ := chain1
    (show b ≠ zero from fun e => nb (e.symm ▸ mem0 1))
    (show b ≠ sing zero from fun e => nb (e.symm ▸ mem1 0))
  exact h ⟨d,c,cd,db,fun t => xb t.2⟩

def B1120 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,2,false⟩,⟨1,3,false⟩,⟨1,4,false⟩] [.mk 0 [⟨0,4,true⟩] []]]]
def E1120 : Example := ⟨.atOne,B1120⟩

theorem proof1120 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1120 := by
  let x : S := sing zero
  change B1120.holds x
  rw [←Block.form_holds]
  simp only [B1120,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ d c, c ∈ᵥ b ∧ d ∈ᵥ a ∧ d ∈ᵥ x ∧ ¬(c = x)))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,nb,h⟩
  obtain ⟨c,cb,ne⟩ := (pair_bound x b).resolve_left nb
  exact h ⟨zero,c,cb,fst_p _ _,self_s _,ne⟩

def B1364 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] []],.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩,⟨1,2,false⟩] []]]
def E1364 : Example := ⟨.atOne,B1364⟩

theorem proof1364 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1364 := by
  let x : S := sing zero
  change B1364.holds x
  rw [←Block.form_holds]
  simp only [B1364,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x)) ∧ ¬(∃ d, d ∈ᵥ a ∧ d ∈ᵥ x ∧ b ∈ᵥ a))
  refine ⟨pair zero (sing x),?_⟩
  rintro ⟨b,u,h⟩
  exact h ⟨zero,fst_p _ _,self_s _,(pair_bound x b).resolve_right u⟩

def B3239 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,2,false⟩,⟨1,4,false⟩] [.mk 0 [⟨0,4,true⟩] []]]]
def E3239 : Example := ⟨.atOne,B3239⟩

theorem proof3239 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3239 := by
  let x : S := sing zero
  change B3239.holds x
  rw [←Block.form_holds]
  simp only [B3239,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, x ∈ᵥ a ∧ ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ d c, c ∈ᵥ b ∧ d ∈ᵥ x ∧ ¬(c = x)))
  refine ⟨add x (pair zero (sing x)),(Frame.insert_iff _ _ _).mpr (.inl rfl),?_⟩
  rintro ⟨b,nb,h⟩
  rcases pair_bound x b with m|⟨c,cb,ne⟩
  · exact nb ((Frame.insert_iff _ _ _).mpr (.inr m))
  · exact h ⟨zero,c,cb,self_s _,ne⟩

def B3251 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] []],.mk 1 [⟨0,3,false⟩,⟨1,2,false⟩] []]]
def E3251 : Example := ⟨.atOne,B3251⟩

theorem proof3251 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3251 := by
  let x : S := sing zero
  change B3251.holds x
  rw [←Block.form_holds]
  simp only [B3251,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, x ∈ᵥ a ∧ ¬(∃ b, ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x)) ∧ ¬(∃ d, d ∈ᵥ x ∧ b ∈ᵥ a))
  refine ⟨add x (pair zero (sing x)),(Frame.insert_iff _ _ _).mpr (.inl rfl),?_⟩
  rintro ⟨b,u,h⟩
  exact h ⟨zero,self_s _,(Frame.insert_iff _ _ _).mpr (.inr ((pair_bound x b).resolve_right u))⟩

def B6107 : Block := .mk 2 [⟨0,1,false⟩,⟨0,2,false⟩] [.mk 1 [] [.mk 0 [⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,4,true⟩] []]]]
def E6107 : Example := ⟨.atOne,B6107⟩

theorem proof6107 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E6107 := by
  let x : S := sing zero
  change B6107.holds x
  rw [←Block.form_holds]
  simp only [B6107,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, a ∈ᵥ b ∧ a ∈ᵥ x ∧ ¬(∃ c, ¬(c ∈ᵥ b) ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(d = x)))
  refine ⟨pair zero (sing x),zero,fst_p _ _,self_s _,?_⟩
  rintro ⟨c,v,h⟩
  exact v ((pair_bound x c).resolve_right h)

def B6112 : Block := .mk 2 [⟨0,2,false⟩,⟨2,1,false⟩] [.mk 1 [] [.mk 0 [⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,4,true⟩] []]]]
def E6112 : Example := ⟨.atOne,B6112⟩

theorem proof6112 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E6112 := by
  let x : S := sing zero
  change B6112.holds x
  rw [←Block.form_holds]
  simp only [B6112,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, a ∈ᵥ x ∧ x ∈ᵥ b ∧ ¬(∃ c, ¬(c ∈ᵥ b) ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(d = x)))
  refine ⟨add x (pair zero (sing x)),zero,self_s _,(Frame.insert_iff _ _ _).mpr (.inl rfl),?_⟩
  rintro ⟨c,v,h⟩
  exact v ((Frame.insert_iff _ _ _).mpr (.inr ((pair_bound x c).resolve_right h)))

def refsH : List Example := [E711,E718,E3104,E3145,E1089,E1090,E1365,E1366,E3249,E5780,E6108,E6113,E777,E788,E806,E1120,E1364,E3239,E3251,E6107,E6112]
theorem refsH_checked {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] :
    ∀ e ∈ refsH, Example.Valid S e := by
  unfold refsH
  refine List.forall_mem_cons.mpr ⟨proof711,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof718,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3104,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3145,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1089,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1090,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1365,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1366,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3249,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof5780,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof6108,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof6113,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof777,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof788,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof806,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1120,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1364,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3239,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3251,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof6107,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof6112,?_⟩
  simp

end Rayo.BoundaryProofs
