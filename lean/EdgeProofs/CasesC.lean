import Rayo.Edge.Helpers

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples Rayo.Edge Rayo.Edge.Help
namespace Rayo.BoundaryProofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def B4629 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,3,false⟩,⟨1,4,true⟩,⟨3,2,false⟩] []]]]]
def E4629 : Example := ⟨.falseOnOrdinals,B4629⟩

theorem proof4629 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4629 := by
  change ∀ n : Nat, ¬B4629.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4629,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(d ∈ᵥ b ∧ c = x ∧ b ∈ᵥ a)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,db,_,ba⟩ := f c ca
  have eb := (f b ba).choose_spec.2.2.1
  have ed := (f d da).choose_spec.2.2.1
  exact ne_of_mem db (ed.trans eb.symm)

def B4634 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,3,false⟩,⟨3,1,false⟩,⟨4,0,false⟩] []]]]]
def E4634 : Example := ⟨.falseOnOrdinals,B4634⟩

theorem proof4634 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4634 := by
  change ∀ n : Nat, ¬B4634.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4634,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(d ∈ᵥ b ∧ b ∈ᵥ c ∧ x ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨u,hu⟩,f⟩ := within_set h
  obtain ⟨c,ca,v⟩ := bottom (ne_iff_mem.mpr ⟨u,hu⟩)
  obtain ⟨d,da,db,bc,_⟩ := f c ca
  exact v d (.tail (.single db) bc) da

def B4635 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,3,false⟩,⟨3,1,false⟩,⟨4,1,false⟩] []]]]]
def E4635 : Example := ⟨.falseOnOrdinals,B4635⟩

theorem proof4635 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4635 := by
  change ∀ n : Nat, ¬B4635.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4635,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(d ∈ᵥ b ∧ b ∈ᵥ c ∧ x ∈ᵥ c)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨u,hu⟩,f⟩ := within_set h
  obtain ⟨c,ca,v⟩ := bottom (ne_iff_mem.mpr ⟨u,hu⟩)
  obtain ⟨d,da,db,bc,_⟩ := f c ca
  exact v d (.tail (.single db) bc) da

def B4636 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,3,false⟩,⟨3,1,false⟩,⟨4,2,false⟩] []]]]]
def E4636 : Example := ⟨.falseOnOrdinals,B4636⟩

theorem proof4636 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4636 := by
  change ∀ n : Nat, ¬B4636.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4636,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(d ∈ᵥ b ∧ b ∈ᵥ c ∧ x ∈ᵥ a)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨u,hu⟩,f⟩ := within_set h
  obtain ⟨c,ca,v⟩ := bottom (ne_iff_mem.mpr ⟨u,hu⟩)
  obtain ⟨d,da,db,bc,_⟩ := f c ca
  exact v d (.tail (.single db) bc) da

def B4637 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,3,false⟩,⟨3,1,false⟩,⟨4,3,false⟩] []]]]]
def E4637 : Example := ⟨.falseOnOrdinals,B4637⟩

theorem proof4637 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4637 := by
  change ∀ n : Nat, ¬B4637.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4637,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(d ∈ᵥ b ∧ b ∈ᵥ c ∧ x ∈ᵥ b)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨u,hu⟩,f⟩ := within_set h
  obtain ⟨c,ca,v⟩ := bottom (ne_iff_mem.mpr ⟨u,hu⟩)
  obtain ⟨d,da,db,bc,_⟩ := f c ca
  exact v d (.tail (.single db) bc) da

def B4669 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,4,false⟩,⟨1,3,true⟩,⟨4,2,false⟩] []]]]]
def E4669 : Example := ⟨.falseOnOrdinals,B4669⟩

theorem proof4669 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4669 := by
  change ∀ n : Nat, ¬B4669.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4669,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(d ∈ᵥ x ∧ c = b ∧ x ∈ᵥ a)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,dx,_,xa⟩ := f c ca
  have e := (f x xa).choose_spec.2.2.1
  have u := (f d da).choose_spec.2.2.1
  exact ne_of_mem dx (u.trans e.symm)

def B4679 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,4,false⟩,⟨3,1,false⟩,⟨4,3,false⟩] []]]]]
def E4679 : Example := ⟨.falseOnOrdinals,B4679⟩

theorem proof4679 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4679 := by
  change ∀ n : Nat, ¬B4679.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4679,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(d ∈ᵥ x ∧ b ∈ᵥ c ∧ x ∈ᵥ b)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,dx,_,xb⟩ := f c ca
  exact no_three dx xb (f d da).choose_spec.2.2.1

def B4685 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,3,false⟩,⟨3,4,true⟩] []]]]]
def E4685 : Example := ⟨.falseOnOrdinals,B4685⟩

theorem proof4685 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4685 := by
  change ∀ n : Nat, ¬B4685.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4685,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ d ∧ c ∈ᵥ b ∧ b = x)))))
  rintro ⟨b,a,h⟩
  obtain ⟨v,f⟩ := within_set h
  obtain ⟨c,ca,u⟩ := last_or_outside (n+3) (ne_iff_mem.mpr v)
  obtain ⟨d,da,cd,cb,e⟩ := f c ca
  exact u d da cd (show c ∈ᵥ x from e ▸ cb)

def B4689 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,3,true⟩,⟨4,0,false⟩] []]]]]
def E4689 : Example := ⟨.falseOnOrdinals,B4689⟩

theorem proof4689 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4689 := by
  change ∀ n : Nat, ¬B4689.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4689,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ d ∧ c = b ∧ x ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,cd,e,_⟩ := f c ca
  have u := (f d da).choose_spec.2.2.1
  exact ne_of_mem cd (e.trans u.symm)

def B4690 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,3,true⟩,⟨4,1,false⟩] []]]]]
def E4690 : Example := ⟨.falseOnOrdinals,B4690⟩

theorem proof4690 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4690 := by
  change ∀ n : Nat, ¬B4690.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4690,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ d ∧ c = b ∧ x ∈ᵥ c)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,cd,e,_⟩ := f c ca
  have u := (f d da).choose_spec.2.2.1
  exact ne_of_mem cd (e.trans u.symm)

def B4691 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,3,true⟩,⟨4,2,false⟩] []]]]]
def E4691 : Example := ⟨.falseOnOrdinals,B4691⟩

theorem proof4691 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4691 := by
  change ∀ n : Nat, ¬B4691.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4691,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ d ∧ c = b ∧ x ∈ᵥ a)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,cd,e,_⟩ := f c ca
  have u := (f d da).choose_spec.2.2.1
  exact ne_of_mem cd (e.trans u.symm)

def B4711 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,3,false⟩,⟨3,0,false⟩,⟨4,0,false⟩] []]]]]
def E4711 : Example := ⟨.falseOnOrdinals,B4711⟩

theorem proof4711 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4711 := by
  change ∀ n : Nat, ¬B4711.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4711,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ b ∧ b ∈ᵥ d ∧ x ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,_,bd,_⟩ := f c ca
  exact cycle bd (f d da).choose_spec.2.1

def B4712 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,3,false⟩,⟨3,0,false⟩,⟨4,1,false⟩] []]]]]
def E4712 : Example := ⟨.falseOnOrdinals,B4712⟩

theorem proof4712 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4712 := by
  change ∀ n : Nat, ¬B4712.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4712,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ b ∧ b ∈ᵥ d ∧ x ∈ᵥ c)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,_,bd,_⟩ := f c ca
  exact cycle bd (f d da).choose_spec.2.1

def B4713 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,3,false⟩,⟨3,0,false⟩,⟨4,2,false⟩] []]]]]
def E4713 : Example := ⟨.falseOnOrdinals,B4713⟩

theorem proof4713 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4713 := by
  change ∀ n : Nat, ¬B4713.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4713,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ b ∧ b ∈ᵥ d ∧ x ∈ᵥ a)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,_,bd,_⟩ := f c ca
  exact cycle bd (f d da).choose_spec.2.1

def B4714 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,3,false⟩,⟨3,0,false⟩,⟨4,3,false⟩] []]]]]
def E4714 : Example := ⟨.falseOnOrdinals,B4714⟩

theorem proof4714 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4714 := by
  change ∀ n : Nat, ¬B4714.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4714,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ b ∧ b ∈ᵥ d ∧ x ∈ᵥ b)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,_,bd,_⟩ := f c ca
  exact cycle bd (f d da).choose_spec.2.1

def B4715 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,3,false⟩,⟨3,2,false⟩,⟨4,0,false⟩] []]]]]
def E4715 : Example := ⟨.falseOnOrdinals,B4715⟩

theorem proof4715 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4715 := by
  change ∀ n : Nat, ¬B4715.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4715,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ b ∧ b ∈ᵥ a ∧ x ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  have ba := (f c ca).choose_spec.2.2.1
  exact ir b (f b ba).choose_spec.2.1

def B4731 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,3,true⟩,⟨4,0,false⟩,⟨4,2,false⟩] []]]]]
def E4731 : Example := ⟨.falseOnOrdinals,B4731⟩

theorem proof4731 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4731 := by
  change ∀ n : Nat, ¬B4731.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4731,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c = b ∧ x ∈ᵥ d ∧ x ∈ᵥ a)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,_,xd,xa⟩ := f c ca
  have e := (f x xa).choose_spec.2.1
  have u := (f d da).choose_spec.2.1
  exact ne_of_mem xd (e.trans u.symm)

def B4734 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,4,false⟩,⟨3,0,false⟩,⟨4,3,false⟩] []]]]]
def E4734 : Example := ⟨.falseOnOrdinals,B4734⟩

theorem proof4734 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4734 := by
  change ∀ n : Nat, ¬B4734.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4734,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ x ∧ b ∈ᵥ d ∧ x ∈ᵥ b)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,_,bd,xb⟩ := f c ca
  exact no_three xb bd (f d da).choose_spec.2.1

def B4739 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,4,true⟩,⟨3,0,false⟩,⟨3,2,false⟩] []]]]]
def E4739 : Example := ⟨.falseOnOrdinals,B4739⟩

theorem proof4739 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4739 := by
  change ∀ n : Nat, ¬B4739.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4739,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(c = x ∧ b ∈ᵥ d ∧ b ∈ᵥ a)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  obtain ⟨d,da,_,bd,ba⟩ := f c ca
  have e := (f b ba).choose_spec.2.1
  have u := (f d da).choose_spec.2.1
  exact ne_of_mem bd (e.trans u.symm)

def B4751 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨3,1,false⟩,⟨3,2,false⟩,⟨4,0,false⟩] []]]]]
def E4751 : Example := ⟨.falseOnOrdinals,B4751⟩

theorem proof4751 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4751 := by
  change ∀ n : Nat, ¬B4751.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4751,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ b ∈ᵥ a ∧ x ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  obtain ⟨⟨c,ca⟩,f⟩ := within_set h
  have ba := (f c ca).choose_spec.2.2.1
  exact ir b (f b ba).choose_spec.2.1

def B4977 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩] [.mk 0 [⟨3,1,false⟩,⟨4,0,false⟩] []]]]]
def E4977 : Example := ⟨.falseOnOrdinals,B4977⟩

theorem proof4977 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E4977 := by
  change ∀ n : Nat, ¬B4977.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B4977,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(∃ d, d ∈ᵥ a ∧ b ∈ᵥ d ∧ ¬(d ∈ᵥ c ∧ ¬(b ∈ᵥ c ∧ x ∈ᵥ d)))))
  rintro ⟨b,a,h⟩
  refine h ⟨erase a b,?_⟩
  rintro ⟨d,da,bd,u⟩
  exact u ⟨erased.mpr ⟨da,(ne_of_mem bd).symm⟩,fun t => (erased.mp t.1).2 rfl⟩

def refsC : List Example := [E4629,E4634,E4635,E4636,E4637,E4669,E4679,E4685,E4689,E4690,E4691,E4711,E4712,E4713,E4714,E4715,E4731,E4734,E4739,E4751,E4977]
theorem refsC_checked {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] :
    ∀ e ∈ refsC, Example.Valid S e := by
  unfold refsC
  refine List.forall_mem_cons.mpr ⟨proof4629,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4634,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4635,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4636,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4637,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4669,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4679,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4685,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4689,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4690,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4691,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4711,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4712,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4713,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4714,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4715,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4731,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4734,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4739,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4751,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof4977,?_⟩
  simp

end Rayo.BoundaryProofs
