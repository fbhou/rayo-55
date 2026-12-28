import Rayo.Edge.Helpers

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples Rayo.Edge Rayo.Edge.Help
namespace Rayo.BoundaryProofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def B3010 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 0 [⟨2,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩,⟨4,0,false⟩] []]]]
def E3010 : Example := ⟨.falseOnOrdinals,B3010⟩

theorem proof3010 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3010 := by
  change ∀ n : Nat, ¬B3010.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3010,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(a ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(d ∈ᵥ c ∧ x ∈ᵥ d))))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a
    let b := sing (sing x)
    have nb : b ≠ zero := ne_iff_mem.mpr ⟨_,self_s _⟩
    have nx : sing x ≠ zero := ne_iff_mem.mpr ⟨_,self_s _⟩
    refine h ⟨pair b (sing x),b,fst_p _ _,fun u => (pmem.mp u).elim nb.symm nx.symm,?_⟩
    rintro ⟨d,db,z⟩
    have e : d = sing x := smem.mp db
    subst d
    exact z ⟨snd_p _ _,self_s _⟩
  · exact h ⟨sing zero,zero,self_s _,fun u => e (smem.mp u),fun ⟨_,v,_⟩ => empty _ v⟩

def B3039 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 0 [⟨2,1,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨2,3,false⟩] []]]]
def E3039 : Example := ⟨.falseOnOrdinals,B3039⟩

theorem proof3039 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3039 := by
  change ∀ n : Nat, ¬B3039.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3039,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(a ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ a ∧ x ∈ᵥ d ∧ ¬(c ∈ᵥ a))))
  rintro ⟨a,h⟩
  by_cases e : ∃ c, c ∈ᵥ a ∧ x ∈ᵥ c
  · obtain ⟨c,ca,xc⟩ := e
    exact h ⟨c,x,xc,cycle ca,fun ⟨_,_,_,z⟩ => z ca⟩
  · exact h ⟨sing (sing a),sing a,self_s _,fun u => apart a (smem.mp u),
      fun ⟨d,da,xd,_⟩ => e ⟨d,da,xd⟩⟩

def B3042 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 0 [⟨3,1,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,2,false⟩] []]]]
def E3042 : Example := ⟨.falseOnOrdinals,B3042⟩

theorem proof3042 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3042 := by
  change ∀ n : Nat, ¬B3042.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3042,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(x ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ a ∧ x ∈ᵥ d ∧ ¬(d ∈ᵥ c))))
  rintro ⟨a,h⟩
  refine h ⟨add zero (erase a x),zero,(Frame.insert_iff _ _ _).mpr (.inl rfl),?_,?_⟩
  · simp [Frame.insert_iff,show x ≠ zero from nz (n+1)]
  · exact fun ⟨_,da,xd,z⟩ =>
      z ((Frame.insert_iff _ _ _).mpr (.inr (erased.mpr ⟨da,(ne_of_mem xd).symm⟩)))

def B3102 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,false⟩] [],.mk 0 [⟨0,1,true⟩,⟨4,2,false⟩] []]]]
def E3102 : Example := ⟨.falseOnOrdinals,B3102⟩

theorem proof3102 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3102 := by
  change ∀ n : Nat, ¬B3102.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3102,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a) ∧ ¬(d = b ∧ x ∈ᵥ c))))
  rintro ⟨a,h⟩
  by_cases e : ∃ c, c ∈ᵥ a ∧ c ≠ zero
  · obtain ⟨c,ca,u⟩ := e
    obtain ⟨b,bc⟩ := ne_iff_mem.mp u
    exact h ⟨c,b,bc,fun ⟨_,_,z,_⟩ => z ca⟩
  · exact h ⟨pair zero x,zero,fst_p _ _,fun ⟨d,da,_,z⟩ =>
      z ⟨filter_none _ e d da,snd_p _ _⟩⟩

def B3107 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,true⟩] [.mk 0 [⟨0,1,false⟩,⟨4,0,false⟩] []]]]]
def E3107 : Example := ⟨.falseOnOrdinals,B3107⟩

theorem proof3107 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3107 := by
  change ∀ n : Nat, ¬B3107.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3107,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(c = a ∧ ¬(d ∈ᵥ b ∧ x ∈ᵥ d)))))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a;exact h ⟨sing zero,zero,self_s _,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨t,ta⟩ := ne_iff_mem.mp e
  obtain ⟨b,ba,u⟩ := min_disjoint ta
  exact h ⟨a,b,ba,fun ⟨d,da,z⟩ => z ⟨rfl,fun v => u d v.1 da⟩⟩

def B3108 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,true⟩] [.mk 0 [⟨0,1,false⟩,⟨4,1,false⟩] []]]]]
def E3108 : Example := ⟨.falseOnOrdinals,B3108⟩

theorem proof3108 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3108 := by
  change ∀ n : Nat, ¬B3108.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3108,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(c = a ∧ ¬(d ∈ᵥ b ∧ x ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a;exact h ⟨sing zero,zero,self_s _,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨t,ta⟩ := ne_iff_mem.mp e
  obtain ⟨b,ba,u⟩ := min_disjoint ta
  exact h ⟨a,b,ba,fun ⟨d,da,z⟩ => z ⟨rfl,fun v => u d v.1 da⟩⟩

def B3109 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,true⟩] [.mk 0 [⟨0,1,false⟩,⟨4,2,false⟩] []]]]]
def E3109 : Example := ⟨.falseOnOrdinals,B3109⟩

theorem proof3109 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3109 := by
  change ∀ n : Nat, ¬B3109.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3109,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(c = a ∧ ¬(d ∈ᵥ b ∧ x ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a;exact h ⟨sing zero,zero,self_s _,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨t,ta⟩ := ne_iff_mem.mp e
  obtain ⟨b,ba,u⟩ := min_disjoint ta
  exact h ⟨a,b,ba,fun ⟨d,da,z⟩ => z ⟨rfl,fun v => u d v.1 da⟩⟩

def B3112 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,true⟩] [.mk 0 [⟨0,4,false⟩,⟨4,1,false⟩] []]]]]
def E3112 : Example := ⟨.falseOnOrdinals,B3112⟩

theorem proof3112 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3112 := by
  change ∀ n : Nat, ¬B3112.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3112,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(c = a ∧ ¬(d ∈ᵥ x ∧ x ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a;exact h ⟨sing zero,zero,self_s _,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨t,ta⟩ := ne_iff_mem.mp e
  by_cases v : ∃ b, b ∈ᵥ a ∧ b ∈ᵥ x
  · obtain ⟨b,ba,bx⟩ := v
    exact h ⟨a,b,ba,fun ⟨_,_,z⟩ => z ⟨rfl,fun j => cycle bx j.2⟩⟩
  · exact h ⟨a,t,ta,fun ⟨d,da,z⟩ => z ⟨rfl,fun j => v ⟨d,da,j.1⟩⟩⟩

def B3113 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,true⟩] [.mk 0 [⟨1,0,false⟩,⟨1,4,true⟩] []]]]]
def E3113 : Example := ⟨.falseOnOrdinals,B3113⟩

theorem proof3113 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3113 := by
  change ∀ n : Nat, ¬B3113.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3113,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(c = a ∧ ¬(b ∈ᵥ d ∧ b = x)))))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a;exact h ⟨sing zero,zero,self_s _,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨t,ta⟩ := ne_iff_mem.mp e
  by_cases v : ∃ b, b ∈ᵥ a ∧ b ≠ x
  · obtain ⟨b,ba,bx⟩ := v
    exact h ⟨a,b,ba,fun ⟨_,_,z⟩ => z ⟨rfl,fun j => bx j.2⟩⟩
  · refine h ⟨a,t,ta,?_⟩
    rintro ⟨d,da,z⟩
    exact z ⟨rfl,fun j => ne_of_mem j.1 (j.2.trans (filter_none _ v d da).symm)⟩

def B3115 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,true⟩] [.mk 0 [⟨1,4,false⟩,⟨4,0,false⟩] []]]]]
def E3115 : Example := ⟨.falseOnOrdinals,B3115⟩

theorem proof3115 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3115 := by
  change ∀ n : Nat, ¬B3115.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3115,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(c = a ∧ ¬(b ∈ᵥ x ∧ x ∈ᵥ d)))))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a;exact h ⟨sing zero,zero,self_s _,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨t,ta⟩ := ne_iff_mem.mp e
  by_cases v : ∃ b, b ∈ᵥ a ∧ ¬b ∈ᵥ x
  · obtain ⟨b,ba,bx⟩ := v
    exact h ⟨a,b,ba,fun ⟨_,_,z⟩ => z ⟨rfl,fun j => bx j.1⟩⟩
  · exact h ⟨a,t,ta,fun ⟨d,da,z⟩ => z ⟨rfl,fun j => cycle (filter_none _ v d da) j.2⟩⟩

def B3152 : Block := .mk 1 [] [.mk 2 [⟨3,0,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨0,1,false⟩,⟨2,3,false⟩] [.mk 0 [⟨0,2,false⟩] []]]]]
def E3152 : Example := ⟨.falseOnOrdinals,B3152⟩

theorem proof3152 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3152 := by
  change ∀ n : Nat, ¬B3152.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3152,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, x ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(d ∈ᵥ b ∧ c ∈ᵥ a ∧ ¬(d ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a;exact h ⟨zero,sing x,self_s _,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨t,ta⟩ := ne_iff_mem.mp e
  obtain ⟨c,ca,v⟩ := min_disjoint ta
  exact h ⟨c,add x a,(Frame.insert_iff _ _ _).mpr (.inl rfl),fun ⟨d,da,z⟩ =>
    z ⟨(Frame.insert_iff _ _ _).mpr (.inr da),ca,fun dc => v d dc da⟩⟩

def B3167 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,3,false⟩,⟨3,4,false⟩] [.mk 0 [⟨2,4,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]
def E3167 : Example := ⟨.falseOnOrdinals,B3167⟩

theorem proof3167 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3167 := by
  change ∀ n : Nat, ¬B3167.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3167,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ a ∧ a ∈ᵥ x ∧ ¬(c ∈ᵥ x ∧ ¬(b ∈ᵥ d)))))
  rintro ⟨a,h⟩
  refine h ⟨num (n+2), num (n+1),step _,?_⟩
  rintro ⟨d,da,ax,z⟩
  exact z ⟨step _,Boundary.lastPair n ax da⟩

def B3199 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨2,0,false⟩] [.mk 0 [⟨3,1,false⟩] [],.mk 1 [⟨0,4,false⟩] [.mk 0 [⟨0,2,false⟩] []]]]
def E3199 : Example := ⟨.falseOnOrdinals,B3199⟩

theorem proof3199 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3199 := by
  change ∀ n : Nat, ¬B3199.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3199,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ a ∈ᵥ b ∧ ¬(x ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ x ∧ ¬(d ∈ᵥ c))))
  rintro ⟨a,h⟩
  let b := sing a
  refine h ⟨add b x,b,(Frame.insert_iff _ _ _).mpr (.inl rfl),self_s _,?_,?_⟩
  · exact fun v => ((Frame.insert_iff _ _ _).mp v).elim (not_single _ _) (ir _)
  · exact fun ⟨_,dx,z⟩ => z ((Frame.insert_iff _ _ _).mpr (.inr dx))

def B3200 : Block := .mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨3,0,false⟩] [.mk 0 [⟨2,1,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨0,2,false⟩] []]]]
def E3200 : Example := ⟨.falseOnOrdinals,B3200⟩

theorem proof3200 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3200 := by
  change ∀ n : Nat, ¬B3200.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3200,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, b ∈ᵥ c ∧ x ∈ᵥ b ∧ ¬(a ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(d ∈ᵥ c))))
  rintro ⟨a,h⟩
  obtain ⟨u,v,ne,xu,xv⟩ := two_links (S := S) (n+1)
  obtain ⟨b,hb,ab⟩ := avoid_one ne a
  have xb : x ∈ᵥ b := hb.elim (fun e => e.symm ▸ xu) (fun e => e.symm ▸ xv)
  exact h ⟨add b a,b,(Frame.insert_iff _ _ _).mpr (.inl rfl),xb,by simp [Frame.insert_iff,ab,ir],
    fun ⟨_,da,z⟩ => z ((Frame.insert_iff _ _ _).mpr (.inr da))⟩

def B3446 : Block := .mk 1 [⟨1,0,false⟩] [.mk 2 [⟨0,2,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨2,1,false⟩] [.mk 0 [⟨0,3,false⟩] []]]]]
def E3446 : Example := ⟨.falseOnOrdinals,B3446⟩

theorem proof3446 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E3446 := by
  change ∀ n : Nat, ¬B3446.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B3446,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, x ∈ᵥ a ∧ ¬(∃ c b, b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(c ∈ᵥ b ∧ ¬(d ∈ᵥ a)))))
  rintro ⟨a,xa,h⟩
  obtain ⟨b,ba,v⟩ := min_disjoint xa
  by_cases e : b = zero
  · subst b;exact h ⟨zero,zero,ba,fun ⟨_,m,_⟩ => empty _ m⟩
  obtain ⟨c,cb⟩ := ne_iff_mem.mp e
  exact h ⟨c,b,ba,fun ⟨d,db,z⟩ => z ⟨cb,v d db⟩⟩

def B2440 : Block := .mk 1 [] [.mk 2 [] [.mk 0 [⟨2,0,false⟩] [],.mk 0 [⟨2,3,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨4,1,false⟩] []]]]
def E2440 : Example := ⟨.falseOnOrdinals,B2440⟩

theorem proof2440 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2440 := by
  change ∀ n : Nat, ¬B2440.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2440,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(a ∈ᵥ b) ∧ ¬(a ∈ᵥ x ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ d ∧ x ∈ᵥ b))))
  rintro ⟨a,h⟩
  by_cases e : a ∈ᵥ x
  · let b := sing x
    exact h ⟨sing (sing b),b,fun m => ne_of_mem e (smem.mp m),
      fun v => v.2 ⟨sing b,self_s _,self_s _,self_s _⟩⟩
  · exact h ⟨zero,zero,empty _,fun v => e v.1⟩

def B2442 : Block := .mk 1 [] [.mk 2 [] [.mk 0 [⟨3,0,false⟩] [],.mk 0 [⟨3,2,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨3,1,false⟩] []]]]
def E2442 : Example := ⟨.falseOnOrdinals,B2442⟩

theorem proof2442 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2442 := by
  change ∀ n : Nat, ¬B2442.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2442,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(x ∈ᵥ b) ∧ ¬(x ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ d ∧ a ∈ᵥ b))))
  rintro ⟨a,h⟩
  by_cases e : x ∈ᵥ a
  · let b := sing a
    exact h ⟨sing (sing b),b,fun m => ne_of_mem e (smem.mp m),
      fun v => v.2 ⟨sing b,self_s _,self_s _,self_s _⟩⟩
  · exact h ⟨zero,zero,empty _,fun v => e v.1⟩

def B289 : Block := .mk 0 [] [.mk 1 [] [.mk 2 [] [.mk 1 [⟨0,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,2,false⟩,⟨2,0,false⟩] []]]]]
def E289 : Example := ⟨.falseOnOrdinals,B289⟩

theorem proof289 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E289 := by
  change ∀ n : Nat, ¬B289.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B289,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ c b, ¬(∃ d, d ∈ᵥ a ∧ x ∈ᵥ d ∧ ¬(b ∈ᵥ d ∧ b ∈ᵥ c ∧ c ∈ᵥ d)))))
  intro h
  refine h ⟨sing (sing x),?_⟩
  rintro ⟨c,b,v⟩
  refine v ⟨sing x,self_s _,self_s _,?_⟩
  rintro ⟨bx,bc,cx⟩
  exact ne_of_mem bc ((smem.mp bx).trans (smem.mp cx).symm)

def B184 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 1 [⟨0,1,false⟩,⟨0,2,false⟩,⟨2,1,false⟩] []]]]]
def E184 : Example := ⟨.falseOnOrdinals,B184⟩

theorem proof184 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E184 := by
  change ∀ n : Nat, ¬B184.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B184,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ c ∧ d ∈ᵥ b ∧ b ∈ᵥ c)))))
  intro h
  refine h ⟨sing (sing x),?_⟩
  rintro ⟨b,v⟩
  refine v ⟨sing x,self_s _,self_s _,?_⟩
  rintro ⟨d,dx,db,bx⟩
  exact ne_of_mem db ((smem.mp dx).trans (smem.mp bx).symm)

def B194 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 1 [⟨0,1,false⟩,⟨2,0,false⟩,⟨2,1,false⟩] []]]]]
def E194 : Example := ⟨.falseOnOrdinals,B194⟩

theorem proof194 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E194 := by
  change ∀ n : Nat, ¬B194.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B194,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ d ∧ b ∈ᵥ c)))))
  intro h
  refine h ⟨sing (sing x),?_⟩
  rintro ⟨b,v⟩
  refine v ⟨sing x,self_s _,self_s _,?_⟩
  rintro ⟨d,dx,bd,bx⟩
  exact ne_of_mem bd ((smem.mp bx).trans (smem.mp dx).symm)

def B251 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨0,3,false⟩,⟨1,3,false⟩,⟨4,3,false⟩] [.mk 0 [⟨2,1,false⟩] []]]]]
def E251 : Example := ⟨.falseOnOrdinals,B251⟩

theorem proof251 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E251 := by
  change ∀ n : Nat, ¬B251.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B251,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ a ∧ x ∈ᵥ a ∧ ¬(b ∈ᵥ d)))))
  intro h
  let z := (zero : S)
  let u := sing z
  let v := sing u
  let a := add x (triple z u v)
  have xa : x ∈ᵥ a := (Frame.insert_iff _ _ _).mpr (.inl rfl)
  have za : z ∈ᵥ a := (Frame.insert_iff _ _ _).mpr (.inr (tm.mpr (.inl rfl)))
  have ua : u ∈ᵥ a := (Frame.insert_iff _ _ _).mpr (.inr (tm.mpr (.inr (.inl rfl))))
  have va : v ∈ᵥ a := (Frame.insert_iff _ _ _).mpr (.inr (tm.mpr (.inr (.inr rfl))))
  refine h ⟨a,?_⟩
  rintro ⟨b,k⟩
  by_cases e : b = z
  · exact k ⟨v,u,self_s _,ua,va,xa,fun m => one_ne ((smem.mp m).symm.trans e)⟩
  · exact k ⟨u,z,self_s _,za,ua,xa,fun m => e (smem.mp m)⟩

def refsG : List Example := [E3010,E3039,E3042,E3102,E3107,E3108,E3109,E3112,E3113,E3115,E3152,E3167,E3199,E3200,E3446,E2440,E2442,E289,E184,E194,E251]
theorem refsG_checked {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] :
    ∀ e ∈ refsG, Example.Valid S e := by
  unfold refsG
  refine List.forall_mem_cons.mpr ⟨proof3010,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3039,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3042,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3102,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3107,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3108,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3109,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3112,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3113,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3115,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3152,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3167,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3199,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3200,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof3446,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2440,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2442,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof289,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof184,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof194,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof251,?_⟩
  simp

end Rayo.BoundaryProofs
