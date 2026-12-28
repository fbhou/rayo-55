import Rayo.RefTools

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples
namespace Rayo.Proofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def T3678 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨0,3,false⟩,⟨3,1,false⟩] []]]]]
def R3678 : Ref := ⟨.fails,T3678⟩

theorem valid3678 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3678 := by
  change ∀ n : Nat, ¬T3678.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3678,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ x ∧ x ∈ᵥ b)))))
  rintro ⟨a,h⟩
  obtain ⟨b,ba,xb,sub⟩ := escape (gap_num (S := S) n) a
  exact h ⟨b,ba,fun ⟨_,cb,z⟩ => z ⟨sub _ cb,fun p => xb p.2⟩⟩

def T3679 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨0,3,false⟩,⟨3,2,false⟩] []]]]]
def R3679 : Ref := ⟨.fails,T3679⟩

theorem valid3679 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3679 := by
  change ∀ n : Nat, ¬T3679.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3679,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ x ∧ x ∈ᵥ a)))))
  rintro ⟨a,h⟩
  by_cases xa : x ∈ᵥ a
  · let b := select a (fun t => ¬t ∈ᵥ x)
    have xb : x ∈ᵥ b := sel.mpr ⟨xa,ir x⟩
    have ba : ¬b ∈ᵥ a := fun k => ir b (sel.mpr ⟨k,cycle xb⟩)
    exact h ⟨b,ba,fun ⟨_,cb,z⟩ => z ⟨(sel.mp cb).1,fun p => (sel.mp cb).2 p.1⟩⟩
  · exact h ⟨a,ir _,fun ⟨_,ca,z⟩ => z ⟨ca,fun t => xa t.2⟩⟩

def T3681 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨1,2,true⟩,⟨3,0,false⟩] []]]]]
def R3681 : Ref := ⟨.fails,T3681⟩

theorem valid3681 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3681 := by
  change ∀ n : Nat, ¬T3681.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3681,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ ¬(b = a ∧ x ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases xa : x ∈ᵥ a
  · obtain ⟨b,ba,xb,s⟩ := escape (gap_num (S := S) n) a
    exact h ⟨b,ba,fun ⟨_,cb,z⟩ => z ⟨s _ cb,fun p => xb (p.1.symm ▸ xa)⟩⟩
  by_cases some : ∃ c, c ∈ᵥ a ∧ x ∈ᵥ c
  · obtain ⟨d,da,xd⟩ := some
    let b := erase a d
    have bd : b ≠ d := fun e => xa (erased.mp (show x ∈ᵥ b from e.symm ▸ xd)).1
    have ba : ¬b ∈ᵥ a := fun k => ir b (erased.mpr ⟨k,bd⟩)
    have ne : b ≠ a := fun e => (erased.mp (show d ∈ᵥ b from e.symm ▸ da)).2 rfl
    exact h ⟨b,ba,fun ⟨_,cb,z⟩ => z ⟨(erased.mp cb).1,fun p => ne p.1⟩⟩
  · exact h ⟨a,ir _,fun ⟨c,ca,z⟩ => z ⟨ca,fun p => some ⟨c,ca,p.2⟩⟩⟩

def T3684 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨3,0,false⟩,⟨3,1,false⟩] []]]]]
def R3684 : Ref := ⟨.fails,T3684⟩

theorem valid3684 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3684 := by
  change ∀ n : Nat, ¬T3684.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3684,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ ¬(x ∈ᵥ c ∧ x ∈ᵥ b)))))
  rintro ⟨a,h⟩
  obtain ⟨b,ba,xb,s⟩ := escape (gap_num (S := S) n) a
  exact h ⟨b,ba,fun ⟨_,cb,z⟩ => z ⟨s _ cb,fun p => xb p.2⟩⟩

def T3868 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,true⟩] [],.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩] [.mk 0 [⟨1,3,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]
def R3868 : Ref := ⟨.fails,T3868⟩

theorem valid3868 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3868 := by
  change ∀ n : Nat, ¬T3868.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3868,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b = a) ∧ ¬(∃ c, c ∈ᵥ a ∧ c ∈ᵥ x ∧ ¬(b ∈ᵥ x ∧ ¬(b ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ x ∧ t ∈ᵥ a
  · obtain ⟨b,bx,ba,v⟩ := num_max (p := fun t => t ∈ᵥ a) (n+2) e
    exact h ⟨b,ne_of_mem ba,fun ⟨c,ca,cx,z⟩ => z ⟨bx,v c cx ca⟩⟩
  · exact h ⟨sing a,(apart a).symm,fun ⟨c,ca,cx,_⟩ => e ⟨c,cx,ca⟩⟩

def T3899 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,2,true⟩] [],.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]]
def R3899 : Ref := ⟨.fails,T3899⟩

theorem valid3899 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3899 := by
  change ∀ n : Nat, ¬T3899.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3899,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b = x) ∧ ¬(∃ c, c ∈ᵥ a ∧ c ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ ¬(c ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ a ∧ t ∈ᵥ x
  · obtain ⟨b,ba,bx,v⟩ := first_in (n+2) e
    exact h ⟨b,ne_of_mem bx,fun ⟨_,ca,_,z⟩ => z ⟨ba,fun cb => v _ cb ca⟩⟩
  · exact h ⟨zero,(nz n).symm,fun ⟨c,ca,cx,_⟩ => e ⟨c,ca,cx⟩⟩

def T3900 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,2,true⟩] [],.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]
def R3900 : Ref := ⟨.fails,T3900⟩

theorem valid3900 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3900 := by
  change ∀ n : Nat, ¬T3900.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3900,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b = x) ∧ ¬(∃ c, c ∈ᵥ a ∧ c ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ x ∧ t ∈ᵥ a
  · obtain ⟨b,bx,ba,v⟩ := num_max (p := fun t => t ∈ᵥ a) (n+2) e
    exact h ⟨b,ne_of_mem bx,fun ⟨c,ca,cx,z⟩ => z ⟨ba,v c cx ca⟩⟩
  · exact h ⟨zero,(nz n).symm,fun ⟨c,ca,cx,_⟩ => e ⟨c,cx,ca⟩⟩

def T3936 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]]
def R3936 : Ref := ⟨.fails,T3936⟩

theorem valid3936 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3936 := by
  change ∀ n : Nat, ¬T3936.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3936,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ c ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ ¬(c ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ a ∧ t ∈ᵥ x
  · obtain ⟨b,ba,bx,v⟩ := first_in (n+2) e
    exact h ⟨b,cycle bx,fun ⟨_,ca,_,z⟩ => z ⟨ba,fun cb => v _ cb ca⟩⟩
  · exact h ⟨zero,empty _,fun ⟨c,ca,cx,_⟩ => e ⟨c,ca,cx⟩⟩

def T3937 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]
def R3937 : Ref := ⟨.fails,T3937⟩

theorem valid3937 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3937 := by
  change ∀ n : Nat, ¬T3937.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3937,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ c ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ x ∧ t ∈ᵥ a
  · obtain ⟨b,bx,ba,v⟩ := num_max (p := fun t => t ∈ᵥ a) (n+2) e
    exact h ⟨b,cycle bx,fun ⟨c,ca,cx,z⟩ => z ⟨ba,v c cx ca⟩⟩
  · exact h ⟨zero,empty _,fun ⟨c,ca,cx,_⟩ => e ⟨c,cx,ca⟩⟩

def T3978 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨0,3,false⟩] []]]]]
def R3978 : Ref := ⟨.fails,T3978⟩

theorem valid3978 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3978 := by
  change ∀ n : Nat, ¬T3978.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3978,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a ∧ x ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ ¬(c ∈ᵥ x)))))
  rintro ⟨a,h⟩
  let b := select a (fun t => ¬t ∈ᵥ x)
  refine h ⟨b,?_,fun ⟨_,cb,z⟩ => z (sel.mp cb)⟩
  rintro ⟨ba,xa⟩
  have xb : x ∈ᵥ b := sel.mpr ⟨xa,ir _⟩
  exact ir b (sel.mpr ⟨ba,cycle xb⟩)

def T4139 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨2,0,false⟩] [],.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,2,false⟩] []]]
def R4139 : Ref := ⟨.fails,T4139⟩

theorem valid4139 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4139 := by
  change ∀ n : Nat, ¬T4139.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T4139,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(¬(x ∈ᵥ b) ∧ ¬(b ∈ᵥ a ∧ x ∈ᵥ a)) ∧ ¬(∃ c, c ∈ᵥ b ∧ c ∈ᵥ a)))
  rintro ⟨a,h⟩
  by_cases xa : x ∈ᵥ a
  · obtain ⟨b,ba,v⟩ := min_disjoint xa
    exact h ⟨b,fun t => t.2 ⟨ba,xa⟩,fun ⟨_,cb,ca⟩ => v _ cb ca⟩
  · exact h ⟨sing x,fun t => t.1 (self_s _),fun ⟨_,cs,ca⟩ => xa (smem.mp cs ▸ ca)⟩

def T4605 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,3,false⟩,⟨3,1,false⟩] []]]]]
def R4605 : Ref := ⟨.fails,T4605⟩

theorem valid4605 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4605 := by
  change ∀ n : Nat, ¬T4605.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T4605,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(c ∈ᵥ b) ∧ ¬(c ∈ᵥ x ∧ x ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ a ∧ t ∈ᵥ x
  · obtain ⟨b,ba,bx,v⟩ := first_in (n+2) e
    exact h ⟨b,fun ⟨_,ca,z⟩ => z ⟨ba,fun m => v _ m ca,fun t => cycle bx t.2⟩⟩
  by_cases hz : a = zero
  · subst a;exact h ⟨zero,fun ⟨c,ca,_⟩ => empty c ca⟩
  obtain ⟨u,hu⟩ := ne_iff_mem.mp hz
  obtain ⟨b,ba,v⟩ := min_disjoint hu
  exact h ⟨b,fun ⟨c,ca,z⟩ => z ⟨ba,fun m => v _ m ca,fun t => e ⟨c,ca,t.1⟩⟩⟩

def T4676 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,3,false⟩] [.mk 0 [⟨0,3,true⟩] []]]]]]
def R4676 : Ref := ⟨.fails,T4676⟩

theorem valid4676 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4676 := by
  change ∀ n : Nat, ¬T4676.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T4676,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ b ∈ᵥ x ∧ ¬(c = x))))))
  rintro ⟨a,h⟩
  by_cases hz : a = zero
  · subst a;exact h ⟨zero,fun ⟨c,ca,_⟩ => empty c ca⟩
  obtain ⟨b,ba,v⟩ := last_or_outside (n+2) hz
  exact h ⟨b,fun ⟨c,ca,z⟩ => z ⟨ba,fun t => v c ca t.1 t.2.1⟩⟩

def T4677 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,3,false⟩] [.mk 0 [⟨2,3,false⟩] []]]]]]
def R4677 : Ref := ⟨.fails,T4677⟩

theorem valid4677 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4677 := by
  change ∀ n : Nat, ¬T4677.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T4677,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ b ∈ᵥ x ∧ ¬(a ∈ᵥ x))))))
  rintro ⟨a,h⟩
  by_cases hz : a = zero
  · subst a;exact h ⟨zero,fun ⟨c,ca,_⟩ => empty c ca⟩
  obtain ⟨b,ba,v⟩ := last_or_outside (n+2) hz
  exact h ⟨b,fun ⟨c,ca,z⟩ => z ⟨ba,fun t => v c ca t.1 t.2.1⟩⟩

def T4678 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,3,false⟩] [.mk 0 [⟨2,3,true⟩] []]]]]]
def R4678 : Ref := ⟨.fails,T4678⟩

theorem valid4678 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4678 := by
  change ∀ n : Nat, ¬T4678.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T4678,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ b ∈ᵥ x ∧ ¬(a = x))))))
  rintro ⟨a,h⟩
  by_cases hz : a = zero
  · subst a;exact h ⟨zero,fun ⟨c,ca,_⟩ => empty c ca⟩
  obtain ⟨b,ba,v⟩ := last_or_outside (n+2) hz
  exact h ⟨b,fun ⟨c,ca,z⟩ => z ⟨ba,fun t => v c ca t.1 t.2.1⟩⟩

def T4679 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨1,3,false⟩] [.mk 0 [⟨3,0,false⟩] []]]]]]
def R4679 : Ref := ⟨.fails,T4679⟩

theorem valid4679 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4679 := by
  change ∀ n : Nat, ¬T4679.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T4679,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ b ∈ᵥ x ∧ ¬(x ∈ᵥ c))))))
  rintro ⟨a,h⟩
  by_cases hz : a = zero
  · subst a;exact h ⟨zero,fun ⟨c,ca,_⟩ => empty c ca⟩
  obtain ⟨b,ba,v⟩ := last_or_outside (n+2) hz
  exact h ⟨b,fun ⟨c,ca,z⟩ => z ⟨ba,fun t => v c ca t.1 t.2.1⟩⟩

def T4855 : Block := .mk 1 [] [.mk 1 [⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] [],.mk 0 [⟨0,3,true⟩] []]]]
def R4855 : Ref := ⟨.fails,T4855⟩

theorem valid4855 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4855 := by
  change ∀ n : Nat, ¬T4855.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T4855,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, x ∈ᵥ b ∧ ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a) ∧ ¬(c = x))))
  rintro ⟨a,h⟩
  by_cases xa : x ∈ᵥ a
  · exact h ⟨a,xa,ir _,fun ⟨_,ca,na,_⟩ => na ca⟩
  let b := add x a
  refine h ⟨b,(insert_iff _ _ _).mpr (.inl rfl),?_,?_⟩
  · intro ba
    exact ir b ((insert_iff _ _ _).mpr (.inr ba))
  · exact fun ⟨_,cb,ca,ne⟩ => ca (((insert_iff _ _ _).mp cb).resolve_left ne)

def T4869 : Block := .mk 1 [] [.mk 1 [⟨1,0,false⟩] [.mk 0 [⟨2,0,false⟩] [.mk 0 [⟨1,2,true⟩] []],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R4869 : Ref := ⟨.fails,T4869⟩

theorem valid4869 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4869 := by
  change ∀ n : Nat, ¬T4869.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T4869,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, a ∈ᵥ b ∧ ¬(x ∈ᵥ b ∧ ¬(a = x)) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  refine h ⟨add a x,(insert_iff _ _ _).mpr (.inl rfl),?_,
    fun ⟨_,cx,z⟩ => z ((insert_iff _ _ _).mpr (.inr cx))⟩
  rintro ⟨xb,ne⟩
  exact ((insert_iff _ _ _).mp xb).elim (Ne.symm ne) (ir _)

def T4871 : Block := .mk 1 [] [.mk 1 [⟨2,0,false⟩] [.mk 0 [⟨1,0,false⟩] [.mk 0 [⟨1,2,true⟩] []],.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R4871 : Ref := ⟨.fails,T4871⟩

theorem valid4871 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R4871 := by
  change ∀ n : Nat, ¬T4871.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T4871,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, x ∈ᵥ b ∧ ¬(a ∈ᵥ b ∧ ¬(a = x)) ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  refine h ⟨add x a,(insert_iff _ _ _).mpr (.inl rfl),?_,
    fun ⟨_,ca,z⟩ => z ((insert_iff _ _ _).mpr (.inr ca))⟩
  rintro ⟨ab,ne⟩
  exact ((insert_iff _ _ _).mp ab).elim ne (ir _)

def T5827 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 0 [] [.mk 0 [⟨0,2,false⟩] [],.mk 0 [⟨3,0,false⟩] []]]]]
def R5827 : Ref := ⟨.fails,T5827⟩

theorem valid5827 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R5827 := by
  change ∀ n : Nat, ¬T5827.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T5827,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(¬(c ∈ᵥ a) ∧ ¬(x ∈ᵥ c)))))
  rintro ⟨a,xa,h⟩
  obtain ⟨b,ba,bx,d⟩ := first_in (a := a) (n+2+1) ⟨x,xa,step _⟩
  refine h ⟨b,ba,?_⟩
  rintro ⟨c,cb,z⟩
  have cs := transitive _ cb bx
  exact z ⟨d _ cb,fun xc => cycle xc ((ins.mp cs).resolve_left (ne_of_mem xc).symm)⟩

def refsC : List Ref := [R3678,R3679,R3681,R3684,R3868,R3899,R3900,R3936,R3937,R3978,R4139,R4605,R4676,R4677,R4678,R4679,R4855,R4869,R4871,R5827]
theorem refsC_checked {S : Type u} [Frame S] [Images S] [Unions S] :
    ∀ r ∈ refsC, Ref.Valid S r := by
  unfold refsC
  refine List.forall_mem_cons.mpr ⟨valid3678,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3679,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3681,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3684,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3868,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3899,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3900,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3936,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3937,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3978,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4139,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4605,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4676,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4677,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4678,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4679,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4855,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4869,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid4871,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid5827,?_⟩
  simp

end Rayo.Proofs
