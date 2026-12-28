import Rayo.Edge.Helpers

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples Rayo.Edge Rayo.Edge.Help
namespace Rayo.BoundaryProofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def B1729 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,true⟩] [],.mk 1 [⟨0,1,false⟩,⟨0,3,false⟩] []]]]
def E1729 : Example := ⟨.atTwo,B1729⟩

theorem proof1729 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1729 := by
  let x : S := num 2
  change B1729.holds x
  rw [←Block.form_holds]
  simp only [B1729,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c = b) ∧ ¬(∃ d, d ∈ᵥ c ∧ d ∈ᵥ a)))
  let u := sing x
  let v := pair x zero
  have ne : u ≠ v := by
    intro e
    have k : zero ∈ᵥ v := snd_p _ _
    rw [←e] at k
    exact nz 0 (smem.mp k).symm
  let a := pair u v
  have contains (c) (hc : c ∈ᵥ a) : x ∈ᵥ c := by
    rcases pmem.mp hc with e|e
    · rw [e];exact self_s _
    · rw [e];exact fst_p _ _
  refine ⟨a,?_⟩
  rintro ⟨b,vb⟩
  obtain ⟨c,k,hb⟩ := avoid_one ne b
  have ca : c ∈ᵥ a := pmem.mpr k
  refine vb ⟨c,ca,contains c ca,hb.symm,?_⟩
  rintro ⟨d,dc,da⟩
  have xd := contains d da
  rcases k with e|e
  · rw [e] at dc
    exact ne_of_mem xd (smem.mp dc).symm
  · rw [e] at dc
    exact (pmem.mp dc).elim (ne_of_mem xd).symm (fun z => empty x (z ▸ xd))

def B963 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,2,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨0,3,true⟩,⟨4,1,false⟩] []]]]
def E963 : Example := ⟨.atTwo,B963⟩

theorem proof963 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E963 := by
  let x : S := num 2
  change B963.holds x
  rw [←Block.form_holds]
  simp only [B963,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ x) ∧ ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ b ∧ ¬(c = a ∧ x ∈ᵥ d)))
  refine ⟨zero,?_⟩
  rintro ⟨b,bx,v⟩
  obtain ⟨d,c,db,cd⟩ := chain1
    (show b ≠ zero from fun e => bx (e.symm ▸ mem0 1))
    (show b ≠ sing zero from fun e => bx (e.symm ▸ mem1 0))
  by_cases xd : x ∈ᵥ d
  · exact v ⟨d,x,xd,db,fun t => nz 0 t.1⟩
  · exact v ⟨d,c,cd,db,fun t => xd t.2⟩

def B970 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,2,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨0,4,false⟩,⟨3,2,false⟩] []]]]
def E970 : Example := ⟨.atTwo,B970⟩

theorem proof970 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E970 := by
  let x : S := num 2
  change B970.holds x
  rw [←Block.form_holds]
  simp only [B970,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ x) ∧ ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ b ∧ ¬(c ∈ᵥ x ∧ a ∈ᵥ b)))
  refine ⟨sing x,?_⟩
  rintro ⟨b,bx,v⟩
  by_cases ab : sing x ∈ᵥ b
  · exact v ⟨sing x,x,self_s _,ab,fun t => ir x t.1⟩
  obtain ⟨d,c,db,cd⟩ := chain1
    (show b ≠ zero from fun e => bx (e.symm ▸ mem0 1))
    (show b ≠ sing zero from fun e => bx (e.symm ▸ mem1 0))
  exact v ⟨d,c,cd,db,fun t => ab t.2⟩

def B974 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,2,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨0,4,true⟩,⟨3,1,false⟩] []]]]
def E974 : Example := ⟨.atTwo,B974⟩

theorem proof974 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E974 := by
  let x : S := num 2
  change B974.holds x
  rw [←Block.form_holds]
  simp only [B974,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ x) ∧ ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ b ∧ ¬(c = x ∧ a ∈ᵥ d)))
  refine ⟨zero,?_⟩
  rintro ⟨b,bx,v⟩
  obtain ⟨d,c,db,cd⟩ := chain1
    (show b ≠ zero from fun e => bx (e.symm ▸ mem0 1))
    (show b ≠ sing zero from fun e => bx (e.symm ▸ mem1 0))
  by_cases zd : zero ∈ᵥ d
  · exact v ⟨d,zero,zd,db,fun t => nz 0 t.1.symm⟩
  · exact v ⟨d,c,cd,db,fun t => zd t.2⟩

def B1136 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,2,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨0,2,false⟩,⟨4,1,false⟩] [.mk 0 [⟨3,1,false⟩] []]]]
def E1136 : Example := ⟨.atTwo,B1136⟩

theorem proof1136 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1136 := by
  let x : S := num 2
  change B1136.holds x
  rw [←Block.form_holds]
  simp only [B1136,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(b ∈ᵥ x) ∧ ¬(∃ d c, c ∈ᵥ d ∧ c ∈ᵥ b ∧ x ∈ᵥ d ∧ ¬(a ∈ᵥ d)))
  refine ⟨zero,?_⟩
  rintro ⟨b,bx,v⟩
  obtain ⟨c,cb,ne⟩ := (pair_bound zero b).resolve_left (by
    intro k
    rcases pmem.mp k with rfl|rfl
    · exact bx (mem0 _)
    · exact bx (mem1 _))
  exact v ⟨pair c x,c,fst_p _ _,cb,snd_p _ _,fun t =>
    (pmem.mp t).elim (Ne.symm ne) (nz 0).symm⟩

def B2056 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨1,3,false⟩] [.mk 0 [⟨2,3,false⟩] [.mk 0 [⟨2,0,false⟩,⟨4,0,false⟩] []]]]]
def E2056 : Example := ⟨.atTwo,B2056⟩

theorem proof2056 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2056 := by
  let x : S := num 2
  change B2056.holds x
  rw [←Block.form_holds]
  simp only [B2056,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ x ∈ᵥ c))))
  let a := orbit x (fun u => sing (pair u x))
  have init : x ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨sing (pair b x),pair b x,self_s _,next_in ba,fun t => t.2 ⟨fst_p _ _,snd_p _ _⟩⟩
  · exact h ⟨sing (pair x x),pair x x,self_s _,next_in init,fun t => ba t.1⟩

def B2174 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,3,false⟩,⟨2,1,false⟩] [.mk 0 [⟨2,3,false⟩] [.mk 0 [⟨1,0,false⟩,⟨4,1,false⟩] []]]]]
def E2174 : Example := ⟨.atTwo,B2174⟩

theorem proof2174 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2174 := by
  let x : S := num 2
  change B2174.holds x
  rw [←Block.form_holds]
  simp only [B2174,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ a ∧ b ∈ᵥ d ∧ ¬(b ∈ᵥ a ∧ ¬(d ∈ᵥ c ∧ x ∈ᵥ d))))
  let a := orbit x (fun u => sing (pair u x))
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨pair b x,sing (pair b x),next_in ba,fst_p _ _,fun t => t.2 ⟨self_s _,snd_p _ _⟩⟩
  · exact h ⟨sing b,x,start_in _ _,self_s _,fun t => ba t.1⟩

def B2231 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,3,false⟩,⟨4,1,false⟩] [.mk 0 [⟨2,3,false⟩] [.mk 0 [⟨1,0,false⟩,⟨2,1,false⟩] []]]]]
def E2231 : Example := ⟨.atTwo,B2231⟩

theorem proof2231 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2231 := by
  let x : S := num 2
  change B2231.holds x
  rw [←Block.form_holds]
  simp only [B2231,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ a ∧ x ∈ᵥ d ∧ ¬(b ∈ᵥ a ∧ ¬(d ∈ᵥ c ∧ b ∈ᵥ d))))
  let a := orbit x (fun u => sing (pair u x))
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨pair b x,sing (pair b x),next_in ba,snd_p _ _,fun t => t.2 ⟨self_s _,fst_p _ _⟩⟩
  · exact h ⟨sing x,x,start_in _ _,self_s _,fun t => ba t.1⟩

def B2302 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,3,false⟩,⟨1,4,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,2,true⟩] [],.mk 0 [⟨1,0,false⟩] []]]]
def E2302 : Example := ⟨.atTwo,B2302⟩

theorem proof2302 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2302 := by
  let x : S := num 2
  change B2302.holds x
  rw [←Block.form_holds]
  simp only [B2302,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ a ∧ d ∈ᵥ x ∧ x ∈ᵥ c ∧ ¬(c = b) ∧ ¬(d ∈ᵥ c)))
  let u := sing x
  let v := pair x u
  have ne : u ≠ v := ne_of_mem (snd_p _ _)
  refine ⟨pair u v,?_⟩
  rintro ⟨b,h⟩
  by_cases z : b = u
  · exact h ⟨zero,v,snd_p _ _,mem0 _,fst_p _ _,fun e => ne (z.symm.trans e.symm),
      fun m => (pmem.mp m).elim (nz 0).symm (fun e => empty x (e.symm ▸ self_s x))⟩
  · exact h ⟨zero,u,fst_p _ _,mem0 _,self_s _,Ne.symm z,fun e => nz 0 (smem.mp e).symm⟩

def B2305 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,3,false⟩,⟨1,4,false⟩,⟨4,0,false⟩] [.mk 0 [⟨1,0,false⟩] [],.mk 0 [⟨1,2,true⟩] []]]]
def E2305 : Example := ⟨.atTwo,B2305⟩

theorem proof2305 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2305 := by
  let x : S := num 2
  change B2305.holds x
  rw [←Block.form_holds]
  simp only [B2305,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ a ∧ d ∈ᵥ x ∧ x ∈ᵥ c ∧ ¬(d ∈ᵥ c) ∧ ¬(d = b)))
  refine ⟨sing (sing x),?_⟩
  rintro ⟨b,h⟩
  obtain ⟨d,t,ne⟩ := avoid_one (apart (zero : S)) b
  have dx : d ∈ᵥ x := t.elim (fun e => e.symm ▸ (show zero ∈ᵥ x from mem0 _))
    (fun e => e.symm ▸ (show sing zero ∈ᵥ x from mem1 _))
  exact h ⟨d,sing x,self_s _,dx,self_s _,fun m => ne_of_mem dx (smem.mp m),ne.symm⟩

def B2350 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨1,3,false⟩,⟨4,3,false⟩] [.mk 0 [⟨2,3,false⟩] [.mk 0 [⟨2,0,false⟩] []]]]]
def E2350 : Example := ⟨.atTwo,B2350⟩

theorem proof2350 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2350 := by
  let x : S := num 2
  change B2350.holds x
  rw [←Block.form_holds]
  simp only [B2350,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c))))
  let a := orbit x (fun u => sing (sing u))
  have init : x ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  rintro ⟨b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨sing (sing b),sing b,self_s _,next_in ba,init,fun t => t.2 (self_s _)⟩
  · exact h ⟨sing (sing x),sing x,self_s _,next_in init,init,fun t => ba t.1⟩

def B4002 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨3,1,false⟩,⟨3,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,false⟩] []]]]
def E4002 : Example := ⟨.atTwo,B4002⟩

theorem proof4002 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4002 := by
  let x : S := num 2
  change B4002.holds x
  rw [←Block.form_holds]
  simp only [B4002,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, ¬(∃ c, ¬(c ∈ᵥ a ∧ x ∈ᵥ a ∧ x ∈ᵥ b) ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(d ∈ᵥ b)))
  let b := sing x
  let a := add x (pair zero b)
  refine ⟨b,a,?_⟩
  rintro ⟨c,u,h⟩
  have t := singleton_or_empty (a := x) (b := c) (fun d hd => smem.mp (filter_none _ h _ hd))
  exact u ⟨(Frame.insert_iff _ _ _).mpr (.inr (pmem.mpr t)),
    (Frame.insert_iff _ _ _).mpr (.inl rfl),self_s _⟩

def B5226 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,4,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,1,true⟩] [],.mk 0 [⟨3,0,false⟩] []]]]
def E5226 : Example := ⟨.atTwo,B5226⟩

theorem proof5226 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E5226 := by
  let x : S := num 2
  change B5226.holds x
  rw [←Block.form_holds]
  simp only [B5226,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ b ∈ᵥ x ∧ x ∈ᵥ d ∧ ¬(d = c) ∧ ¬(b ∈ᵥ d)))
  let u := sing x
  let v := pair x u
  have ne : u ≠ v := ne_of_mem (snd_p _ _)
  refine ⟨zero,pair u v,?_⟩
  rintro ⟨c,h⟩
  by_cases z : c = u
  · exact h ⟨v,snd_p _ _,mem0 _,fst_p _ _,fun e => ne (z.symm.trans e.symm),
      fun m => (pmem.mp m).elim (nz 0).symm (fun e => empty x (e.symm ▸ self_s x))⟩
  · exact h ⟨u,fst_p _ _,mem0 _,self_s _,Ne.symm z,fun e => nz 0 (smem.mp e).symm⟩

def B5799 : Block := .mk 2 [⟨2,0,false⟩] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨0,3,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] []]]]
def E5799 : Example := ⟨.atTwo,B5799⟩

theorem proof5799 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E5799 := by
  let x : S := num 2
  change B5799.holds x
  rw [←Block.form_holds]
  simp only [B5799,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ b a, x ∈ᵥ a ∧ ¬(∃ c, ¬(c ∈ᵥ a ∧ c ∈ᵥ x) ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(d = b)))
  refine ⟨zero,succ x,step _,?_⟩
  rintro ⟨c,u,h⟩
  have hc := (pair_bound zero c).resolve_right h
  have cx : c ∈ᵥ x := by
    rcases pmem.mp hc with rfl|rfl
    · exact mem0 _
    · exact mem1 _
  exact u ⟨ins.mpr (.inr cx),cx⟩

def refsI : List Example := [E1729,E963,E970,E974,E1136,E2056,E2174,E2231,E2302,E2305,E2350,E4002,E5226,E5799]
theorem refsI_checked {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] :
    ∀ e ∈ refsI, Example.Valid S e := by
  unfold refsI
  refine List.forall_mem_cons.mpr ⟨proof1729,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof963,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof970,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof974,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1136,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2056,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2174,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2231,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2302,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2305,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2350,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4002,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof5226,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof5799,?_⟩
  simp

end Rayo.BoundaryProofs
