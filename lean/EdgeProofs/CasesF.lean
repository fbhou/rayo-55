import Rayo.Edge.Helpers

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples Rayo.Edge Rayo.Edge.Help
namespace Rayo.BoundaryProofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def B727 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,2,false⟩,⟨3,0,false⟩] []]]]
def E727 : Example := ⟨.falseOnOrdinals,B727⟩

theorem proof727 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E727 := by
  change ∀ n : Nat, ¬B727.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B727,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(∃ d, d ∈ᵥ b ∧ c ∈ᵥ b ∧ a ∈ᵥ d))))
  rintro ⟨a,h⟩
  let d := sing a
  let b := add d x
  have xb : ¬x ∈ᵥ b := fun m => ((Frame.insert_iff _ _ _).mp m).elim (not_single _ _) (ir _)
  refine h ⟨b,xb,?_⟩
  rintro ⟨c,cx,z⟩
  exact z ⟨d,(Frame.insert_iff _ _ _).mpr (.inl rfl),(Frame.insert_iff _ _ _).mpr (.inr cx),self_s _⟩

def B1486 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,4,false⟩,⟨4,0,false⟩] []]]]]
def E1486 : Example := ⟨.falseOnOrdinals,B1486⟩

theorem proof1486 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1486 := by
  change ∀ n : Nat, ¬B1486.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1486,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ d ∧ ¬(c ∈ᵥ d ∧ c ∈ᵥ x ∧ x ∈ᵥ d)))))
  rintro ⟨a,h⟩
  refine h ⟨sing (sing a),?_⟩
  rintro ⟨c,z⟩
  exact z ⟨sing a,self_s _,self_s _,fun ⟨ca,cx,xa⟩ =>
    ne_of_mem cx ((smem.mp ca).trans (smem.mp xa).symm)⟩

def B1489 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨1,0,false⟩,⟨4,0,false⟩,⟨4,1,false⟩] []]]]]
def E1489 : Example := ⟨.falseOnOrdinals,B1489⟩

theorem proof1489 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1489 := by
  change ∀ n : Nat, ¬B1489.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1489,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(∃ d, d ∈ᵥ b ∧ a ∈ᵥ d ∧ ¬(c ∈ᵥ d ∧ x ∈ᵥ d ∧ x ∈ᵥ c)))))
  rintro ⟨a,h⟩
  refine h ⟨sing (sing a),?_⟩
  rintro ⟨c,z⟩
  exact z ⟨sing a,self_s _,self_s _,fun ⟨ca,xa,xc⟩ =>
    ne_of_mem xc ((smem.mp xa).trans (smem.mp ca).symm)⟩

def B1500 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨4,0,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,3,false⟩,⟨3,0,false⟩] []]]]]
def E1500 : Example := ⟨.falseOnOrdinals,B1500⟩

theorem proof1500 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1500 := by
  change ∀ n : Nat, ¬B1500.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1500,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(∃ d, d ∈ᵥ b ∧ x ∈ᵥ d ∧ ¬(c ∈ᵥ d ∧ c ∈ᵥ a ∧ a ∈ᵥ d)))))
  rintro ⟨a,h⟩
  refine h ⟨sing (sing x),?_⟩
  rintro ⟨c,z⟩
  exact z ⟨sing x,self_s _,self_s _,fun ⟨cx,ca,ax⟩ =>
    ne_of_mem ca ((smem.mp cx).trans (smem.mp ax).symm)⟩

def B1508 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨4,0,false⟩] [.mk 0 [⟨1,0,false⟩,⟨3,0,false⟩,⟨3,1,false⟩] []]]]]
def E1508 : Example := ⟨.falseOnOrdinals,B1508⟩

theorem proof1508 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1508 := by
  change ∀ n : Nat, ¬B1508.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1508,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(∃ d, d ∈ᵥ b ∧ x ∈ᵥ d ∧ ¬(c ∈ᵥ d ∧ a ∈ᵥ d ∧ a ∈ᵥ c)))))
  rintro ⟨a,h⟩
  refine h ⟨sing (sing x),?_⟩
  rintro ⟨c,z⟩
  exact z ⟨sing x,self_s _,self_s _,fun ⟨cx,ax,ac⟩ =>
    ne_of_mem ac ((smem.mp ax).trans (smem.mp cx).symm)⟩

def B2460 : Block := .mk 1 [] [.mk 2 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨0,4,false⟩] [.mk 0 [⟨1,3,false⟩,⟨4,2,false⟩] []]]]
def E2460 : Example := ⟨.falseOnOrdinals,B2460⟩

theorem proof2460 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2460 := by
  change ∀ n : Nat, ¬B2460.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2460,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(b ∈ᵥ c) ∧ ¬(∃ d, d ∈ᵥ a ∧ d ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ x ∈ᵥ c))))
  rintro ⟨a,h⟩
  by_cases u : ∃ t, t ∈ᵥ a ∧ t ∈ᵥ x
  · obtain ⟨b,ba,bx⟩ := u
    exact h ⟨sing x,b,fun t => ne_of_mem bx (smem.mp t),fun ⟨_,_,_,z⟩ => z ⟨ba,self_s _⟩⟩
  · exact h ⟨zero,zero,ir _,fun ⟨d,da,dx,_⟩ => u ⟨d,da,dx⟩⟩

def B2530 : Block := .mk 1 [] [.mk 2 [] [.mk 0 [⟨3,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,1,false⟩,⟨2,3,false⟩] []]]]
def E2530 : Example := ⟨.falseOnOrdinals,B2530⟩

theorem proof2530 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2530 := by
  change ∀ n : Nat, ¬B2530.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2530,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(x ∈ᵥ b) ∧ ¬(∃ d, d ∈ᵥ a ∧ x ∈ᵥ d ∧ ¬(d ∈ᵥ b ∧ c ∈ᵥ a))))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a; exact h ⟨zero,zero,empty _,fun ⟨_,m,_⟩ => empty _ m⟩
  obtain ⟨c,ca⟩ := ne_iff_mem.mp e
  exact h ⟨c,erase a x,by simp,fun ⟨_,da,xd,z⟩ =>
    z ⟨erased.mpr ⟨da,(ne_of_mem xd).symm⟩,ca⟩⟩

def B2534 : Block := .mk 1 [] [.mk 2 [] [.mk 0 [⟨3,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨2,1,false⟩,⟨2,3,false⟩] []]]]
def E2534 : Example := ⟨.falseOnOrdinals,B2534⟩

theorem proof2534 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2534 := by
  change ∀ n : Nat, ¬B2534.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2534,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(x ∈ᵥ b) ∧ ¬(∃ d, d ∈ᵥ a ∧ x ∈ᵥ d ∧ ¬(c ∈ᵥ b ∧ c ∈ᵥ a))))
  rintro ⟨a,h⟩
  by_cases e : ∃ d, d ∈ᵥ a ∧ x ∈ᵥ d
  · obtain ⟨c,ca,xc⟩ := e
    exact h ⟨c,sing c,fun t => ne_of_mem xc (smem.mp t),fun ⟨_,_,_,z⟩ => z ⟨self_s _,ca⟩⟩
  · exact h ⟨zero,zero,empty _,fun ⟨_,da,xd,_⟩ => e ⟨_,da,xd⟩⟩

def B2643 : Block := .mk 1 [] [.mk 2 [] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨1,2,false⟩,⟨1,3,false⟩] [.mk 0 [⟨0,4,false⟩,⟨4,2,false⟩] []]]]]
def E2643 : Example := ⟨.falseOnOrdinals,B2643⟩

theorem proof2643 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2643 := by
  change ∀ n : Nat, ¬B2643.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2643,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(∃ d, d ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ b ∈ᵥ a ∧ ¬(d ∈ᵥ x ∧ x ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ b, b ∈ᵥ a ∧ b ≠ x
  · obtain ⟨b,ba,ne⟩ := e
    exact h ⟨sing b,b,fun ⟨_,_,z⟩ => z ⟨self_s _,ba,fun t => ne (smem.mp t.2).symm⟩⟩
  have sx : ∀ d, d ∈ᵥ a → d = x := filter_none _ e
  refine h ⟨sing x,x,?_⟩
  rintro ⟨d,da,v⟩
  have eq := sx d da
  subst d
  exact v ⟨self_s _,da,fun t => ir _ t.1⟩

def B2644 : Block := .mk 1 [] [.mk 2 [] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨1,2,false⟩,⟨1,3,false⟩] [.mk 0 [⟨1,0,false⟩,⟨4,2,false⟩] []]]]]
def E2644 : Example := ⟨.falseOnOrdinals,B2644⟩

theorem proof2644 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2644 := by
  change ∀ n : Nat, ¬B2644.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2644,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(∃ d, d ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ b ∈ᵥ a ∧ ¬(b ∈ᵥ d ∧ x ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ b, b ∈ᵥ a ∧ b ≠ x
  · obtain ⟨b,ba,ne⟩ := e
    exact h ⟨sing b,b,fun ⟨_,_,z⟩ => z ⟨self_s _,ba,fun t => ne (smem.mp t.2).symm⟩⟩
  have sx : ∀ d, d ∈ᵥ a → d = x := filter_none _ e
  refine h ⟨sing x,x,?_⟩
  rintro ⟨d,da,v⟩
  have eq := sx d da
  subst d
  exact v ⟨self_s _,da,fun t => ir _ t.1⟩

def B2645 : Block := .mk 1 [] [.mk 2 [] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨1,2,false⟩,⟨1,3,false⟩] [.mk 0 [⟨4,0,false⟩,⟨4,2,false⟩] []]]]]
def E2645 : Example := ⟨.falseOnOrdinals,B2645⟩

theorem proof2645 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2645 := by
  change ∀ n : Nat, ¬B2645.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2645,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(∃ d, d ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ b ∈ᵥ a ∧ ¬(x ∈ᵥ d ∧ x ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ b, b ∈ᵥ a ∧ b ≠ x
  · obtain ⟨b,ba,ne⟩ := e
    exact h ⟨sing b,b,fun ⟨_,_,z⟩ => z ⟨self_s _,ba,fun t => ne (smem.mp t.2).symm⟩⟩
  have sx : ∀ d, d ∈ᵥ a → d = x := filter_none _ e
  refine h ⟨sing x,x,?_⟩
  rintro ⟨d,da,v⟩
  have eq := sx d da
  subst d
  exact v ⟨self_s _,da,fun t => ir _ t.1⟩

def B2712 : Block := .mk 1 [] [.mk 2 [] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨1,3,false⟩,⟨2,3,false⟩] [.mk 0 [⟨1,0,false⟩,⟨4,2,false⟩] []]]]]
def E2712 : Example := ⟨.trueOnOrdinals,B2712⟩

theorem proof2712 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2712 := by
  change ∀ n : Nat, B2712.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2712,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ∃ a, ¬(∃ c b, ¬(∃ d, d ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ a ∧ ¬(b ∈ᵥ d ∧ x ∈ᵥ c))))
  obtain ⟨a,_,ini,u⟩ := containing x
  refine ⟨a,?_⟩
  rintro ⟨c,b,h⟩
  by_cases ba : b ∈ᵥ a
  · exact h ⟨pair b x,(u b ba).2,fun z => z.2.2 ⟨fst_p _ _,(u c z.2.1).1⟩⟩
  · exact h ⟨sing x,ini,fun z => ba z.1⟩

def B2757 : Block := .mk 1 [] [.mk 2 [] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨1,3,false⟩,⟨2,4,true⟩] [.mk 0 [⟨1,0,false⟩,⟨1,2,false⟩] []]]]]
def E2757 : Example := ⟨.falseOnOrdinals,B2757⟩

theorem proof2757 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2757 := by
  change ∀ n : Nat, ¬B2757.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2757,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(∃ d, d ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ c = x ∧ ¬(b ∈ᵥ d ∧ b ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases hz : a = zero
  · subst a;exact h ⟨zero,zero,fun ⟨_,m,_⟩ => empty _ m⟩
  obtain ⟨b,ba,u⟩ := last_or_outside (n+3) hz
  exact h ⟨x,b,fun ⟨d,da,z⟩ => z ⟨ba,rfl,fun t => u d da t.1 t.2⟩⟩

def B2769 : Block := .mk 1 [] [.mk 2 [] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨1,3,false⟩,⟨4,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,2,false⟩] []]]]]
def E2769 : Example := ⟨.falseOnOrdinals,B2769⟩

theorem proof2769 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2769 := by
  change ∀ n : Nat, ¬B2769.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2769,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(∃ d, d ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(b ∈ᵥ d ∧ b ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ b, b ∈ᵥ a ∧ b ≠ x
  · obtain ⟨b,ba,ne⟩ := e
    exact h ⟨sing x,b,fun ⟨_,_,z⟩ => z ⟨ba,self_s _,fun t => ne (smem.mp t.2)⟩⟩
  have sx : ∀ d, d ∈ᵥ a → d = x := filter_none _ e
  refine h ⟨sing x,x,?_⟩
  rintro ⟨d,da,v⟩
  have eq := sx d da
  subst d
  exact v ⟨da,self_s _,fun t => ir _ t.1⟩

def B2770 : Block := .mk 1 [] [.mk 2 [] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨1,3,false⟩,⟨4,2,false⟩] [.mk 0 [⟨1,2,false⟩,⟨4,0,false⟩] []]]]]
def E2770 : Example := ⟨.falseOnOrdinals,B2770⟩

theorem proof2770 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E2770 := by
  change ∀ n : Nat, ¬B2770.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B2770,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ c b, ¬(∃ d, d ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(b ∈ᵥ c ∧ x ∈ᵥ d)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ b, b ∈ᵥ a ∧ b ≠ x
  · obtain ⟨b,ba,ne⟩ := e
    exact h ⟨sing x,b,fun ⟨_,_,z⟩ => z ⟨ba,self_s _,fun t => ne (smem.mp t.1)⟩⟩
  have sx : ∀ d, d ∈ᵥ a → d = x := filter_none _ e
  refine h ⟨sing x,x,?_⟩
  rintro ⟨d,da,v⟩
  have eq := sx d da
  subst d
  exact v ⟨da,self_s _,fun t => ir _ t.2⟩

def refsF : List Example := [E727,E1486,E1489,E1500,E1508,E2460,E2530,E2534,E2643,E2644,E2645,E2712,E2757,E2769,E2770]
theorem refsF_checked {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] :
    ∀ e ∈ refsF, Example.Valid S e := by
  unfold refsF
  refine List.forall_mem_cons.mpr ⟨proof727,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1486,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1489,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1500,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1508,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2460,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2530,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2534,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2643,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2644,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2645,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2712,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2757,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2769,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof2770,?_⟩
  simp

end Rayo.BoundaryProofs
