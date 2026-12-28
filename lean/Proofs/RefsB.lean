import Rayo.RefTools

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples
namespace Rayo.Proofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def T3286 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨3,2,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R3286 : Ref := ⟨.fails,T3286⟩

theorem valid3286 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3286 := by
  change ∀ n : Nat, ¬T3286.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3286,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(a ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ x ∈ᵥ a ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  obtain ⟨b,s,_,_,ba,_,ab,_⟩ := high (erase x a) a x
  refine h ⟨b,by exact ba,by simp [ab],?_⟩
  rintro ⟨c,cx,xa,z⟩
  exact z (s _ (erased.mpr ⟨cx,path_ne (.tail (.single cx) xa)⟩))

def T3290 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R3290 : Ref := ⟨.fails,T3290⟩

theorem valid3290 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3290 := by
  change ∀ n : Nat, ¬T3290.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3290,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  obtain ⟨b,s,_,_,ba,_,_,xb⟩ := high (erase a x) a x
  exact h ⟨b,ba,by simp [xb],fun ⟨_,ca,xc,z⟩ => z (s _ (erased.mpr ⟨ca,(ne_of_mem xc).symm⟩))⟩

def T3304 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,true⟩] [],.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R3304 : Ref := ⟨.fails,T3304⟩

theorem valid3304 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3304 := by
  change ∀ n : Nat, ¬T3304.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3304,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b = a) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  obtain ⟨b,s,ne,_,_,_,_,xb⟩ := high (erase a x) a x
  exact h ⟨b,ne,by simp [xb],fun ⟨_,ca,xc,z⟩ => z (s _ (erased.mpr ⟨ca,(ne_of_mem xc).symm⟩))⟩

def T3312 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,2,false⟩] [],.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R3312 : Ref := ⟨.fails,T3312⟩

theorem valid3312 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3312 := by
  change ∀ n : Nat, ¬T3312.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3312,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ x) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  obtain ⟨b,s,_,_,_,bx,_,xb⟩ := high (erase a x) a x
  exact h ⟨b,bx,by simp [xb],fun ⟨_,ca,xc,z⟩ => z (s _ (erased.mpr ⟨ca,(ne_of_mem xc).symm⟩))⟩

def T3319 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,2,true⟩] [],.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R3319 : Ref := ⟨.fails,T3319⟩

theorem valid3319 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3319 := by
  change ∀ n : Nat, ¬T3319.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3319,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b = x) ∧ ¬(a ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ a ∈ᵥ c ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  obtain ⟨b,s,_,ne,_,_,ab,_⟩ := high (erase x a) a x
  exact h ⟨b,ne,by simp [ab],fun ⟨_,cx,ac,z⟩ => z (s _ (erased.mpr ⟨cx,(ne_of_mem ac).symm⟩))⟩

def T3321 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,2,true⟩] [],.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨3,2,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R3321 : Ref := ⟨.fails,T3321⟩

theorem valid3321 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3321 := by
  change ∀ n : Nat, ¬T3321.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3321,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b = x) ∧ ¬(a ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ x ∈ᵥ a ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  obtain ⟨b,s,_,ne,_,_,ab,_⟩ := high (erase x a) a x
  exact h ⟨b,ne,by simp [ab],fun ⟨_,cx,xa,z⟩ => z (s _ (erased.mpr ⟨cx,path_ne (.tail (.single cx) xa)⟩))⟩

def T3325 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,2,true⟩] [],.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R3325 : Ref := ⟨.fails,T3325⟩

theorem valid3325 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3325 := by
  change ∀ n : Nat, ¬T3325.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3325,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b = x) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  obtain ⟨b,s,_,ne,_,_,_,xb⟩ := high (erase a x) a x
  exact h ⟨b,ne,by simp [xb],fun ⟨_,ca,xc,z⟩ => z (s _ (erased.mpr ⟨ca,(ne_of_mem xc).symm⟩))⟩

def T3329 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R3329 : Ref := ⟨.fails,T3329⟩

theorem valid3329 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3329 := by
  change ∀ n : Nat, ¬T3329.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3329,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(a ∈ᵥ b) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  exact h ⟨erase a x,fun v => ir a (erased.mp v).1,by simp,
    fun ⟨_,ca,xc,z⟩ => z (erased.mpr ⟨ca,(ne_of_mem xc).symm⟩)⟩

def T3330 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R3330 : Ref := ⟨.fails,T3330⟩

theorem valid3330 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3330 := by
  change ∀ n : Nat, ¬T3330.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3330,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(a ∈ᵥ b) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ a ∈ᵥ c ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  exact h ⟨erase x a,by simp,fun v => ir x (erased.mp v).1,
    fun ⟨_,cx,ac,z⟩ => z (erased.mpr ⟨cx,(ne_of_mem ac).symm⟩)⟩

def T3377 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,0,false⟩,⟨2,1,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R3377 : Ref := ⟨.fails,T3377⟩

theorem valid3377 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3377 := by
  change ∀ n : Nat, ¬T3377.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3377,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(a ∈ᵥ b ∧ x ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  obtain ⟨b,s,_,_,ba,_,ab,_⟩ := high x a x
  exact h ⟨b,ba,fun p => cycle (ab.mp p.1) p.2,fun ⟨_,cx,z⟩ => z (s _ cx)⟩

def T3433 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 0 [⟨0,1,false⟩,⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] []]]]
def R3433 : Ref := ⟨.fails,T3433⟩

theorem valid3433 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3433 := by
  change ∀ n : Nat, ¬T3433.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3433,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(b ∈ᵥ a ∧ b ∈ᵥ x) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a))))
  rintro ⟨a,h⟩
  obtain ⟨b,ba,xb,s⟩ := escape (gap_num (S := S) n) a
  exact h ⟨b,xb,fun t => ba t.1,fun ⟨_,cb,z⟩ => z (s _ cb)⟩

def T3449 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 0 [⟨2,1,false⟩] [.mk 0 [⟨0,1,false⟩] [.mk 1 [⟨0,1,false⟩,⟨0,2,false⟩] []]]]]
def R3449 : Ref := ⟨.fails,T3449⟩

theorem valid3449 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3449 := by
  change ∀ n : Nat, ¬T3449.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3449,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(x ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ b ∧ c ∈ᵥ a)))))
  rintro ⟨a,h⟩
  by_cases m : x ∈ᵥ a
  · obtain ⟨b,ba,d⟩ := min_disjoint m
    exact h ⟨b,fun xb => d _ xb m,fun t => t.2 ⟨ba,fun ⟨_,cb,ca⟩ => d _ cb ca⟩⟩
  · exact h ⟨zero,empty _,fun t => m t.1⟩

def T3509 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] [],.mk 0 [⟨0,2,false⟩,⟨3,0,false⟩] []]]]
def R3509 : Ref := ⟨.fails,T3509⟩

theorem valid3509 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3509 := by
  change ∀ n : Nat, ¬T3509.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3509,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x) ∧ ¬(c ∈ᵥ a ∧ x ∈ᵥ c))))
  rintro ⟨a,h⟩
  let b := add x (select a (x ∈ᵥ ·))
  have xb : x ∈ᵥ b := (insert_iff _ _ _).mpr (.inl rfl)
  refine h ⟨b,fun ba => ir b ((insert_iff _ _ _).mpr (.inr (sel.mpr ⟨ba,xb⟩))),?_⟩
  rintro ⟨c,cb,ne,z⟩
  exact z (sel.mp (((insert_iff _ _ _).mp cb).resolve_left ne))

def T3662 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,3,true⟩] [],.mk 0 [⟨0,1,false⟩,⟨3,1,false⟩] []]]]
def R3662 : Ref := ⟨.fails,T3662⟩

theorem valid3662 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3662 := by
  change ∀ n : Nat, ¬T3662.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3662,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(a ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(b = x) ∧ ¬(c ∈ᵥ b ∧ x ∈ᵥ b))))
  rintro ⟨a,h⟩
  by_cases e : a = x
  · subst a
    exact h ⟨x,ir _,fun ⟨_,_,ne,_⟩ => ne rfl⟩
  · exact h ⟨add x a,by simp [insert_iff,e,ir],fun ⟨_,ca,_,z⟩ => z
      ⟨(insert_iff _ _ _).mpr (.inr ca),(insert_iff _ _ _).mpr (.inl rfl)⟩⟩

def T3663 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨2,3,true⟩] [],.mk 0 [⟨0,1,false⟩,⟨3,1,false⟩] []]]]
def R3663 : Ref := ⟨.fails,T3663⟩

theorem valid3663 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3663 := by
  change ∀ n : Nat, ¬T3663.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3663,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(a ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(a = x) ∧ ¬(c ∈ᵥ b ∧ x ∈ᵥ b))))
  rintro ⟨a,h⟩
  by_cases e : a = x
  · exact h ⟨zero,empty _,fun ⟨_,_,ne,_⟩ => ne e⟩
  · exact h ⟨add x a,by simp [insert_iff,e,ir],fun ⟨_,ca,_,z⟩ => z
      ⟨(insert_iff _ _ _).mpr (.inr ca),(insert_iff _ _ _).mpr (.inl rfl)⟩⟩

def T3664 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,2,true⟩,⟨3,1,false⟩] []]]]
def R3664 : Ref := ⟨.fails,T3664⟩

theorem valid3664 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3664 := by
  change ∀ n : Nat, ¬T3664.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3664,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(a ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(c ∈ᵥ b) ∧ ¬(c = a ∧ x ∈ᵥ b))))
  rintro ⟨a,h⟩
  refine h ⟨erase (succ x) a,by simp,?_⟩
  rintro ⟨c,cx,nc,z⟩
  have e : c = a := Classical.byContradiction fun ne => nc (erased.mpr ⟨ins.mpr (.inr cx),ne⟩)
  subst c
  exact z ⟨rfl,erased.mpr ⟨step _,(ne_of_mem cx).symm⟩⟩

def T3665 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,3,true⟩,⟨2,1,false⟩] []]]]
def R3665 : Ref := ⟨.fails,T3665⟩

theorem valid3665 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3665 := by
  change ∀ n : Nat, ¬T3665.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3665,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(c ∈ᵥ b) ∧ ¬(c = x ∧ a ∈ᵥ b))))
  rintro ⟨a,h⟩
  refine h ⟨erase (succ a) x,by simp,?_⟩
  rintro ⟨c,ca,nc,z⟩
  have e : c = x := Classical.byContradiction fun ne => nc (erased.mpr ⟨ins.mpr (.inr ca),ne⟩)
  subst c
  exact z ⟨rfl,erased.mpr ⟨step _,(ne_of_mem ca).symm⟩⟩

def T3666 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [],.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩] []]]]
def R3666 : Ref := ⟨.fails,T3666⟩

theorem valid3666 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3666 := by
  change ∀ n : Nat, ¬T3666.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3666,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a) ∧ ¬(c ∈ᵥ b ∧ a ∈ᵥ b))))
  rintro ⟨a,h⟩
  by_cases e : x = a
  · subst a
    exact h ⟨zero,empty _,fun ⟨_,_,v,_⟩ => v (mem0 _)⟩
  by_cases m : x ∈ᵥ a
  · exact h ⟨x,ir _,fun ⟨_,_,v,_⟩ => v m⟩
  · exact h ⟨succ a,fun v => (ins.mp v).elim e m,
      fun ⟨_,ca,_,z⟩ => z ⟨ins.mpr (.inr ca),step _⟩⟩

def T3675 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨1,2,false⟩] [],.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩] []]]]
def R3675 : Ref := ⟨.fails,T3675⟩

theorem valid3675 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3675 := by
  change ∀ n : Nat, ¬T3675.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3675,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(b ∈ᵥ a) ∧ ¬(c ∈ᵥ b ∧ a ∈ᵥ b))))
  rintro ⟨a,h⟩
  by_cases e : x = a
  · subst a
    exact h ⟨zero,empty _,fun ⟨_,_,v,_⟩ => v (mem0 _)⟩
  · exact h ⟨add a x,by simp [insert_iff,e,ir],fun ⟨_,cx,_,z⟩ => z
      ⟨(insert_iff _ _ _).mpr (.inr cx),(insert_iff _ _ _).mpr (.inl rfl)⟩⟩

def T3676 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨1,2,true⟩] [],.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩] []]]]
def R3676 : Ref := ⟨.fails,T3676⟩

theorem valid3676 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3676 := by
  change ∀ n : Nat, ¬T3676.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3676,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(b = a) ∧ ¬(c ∈ᵥ b ∧ a ∈ᵥ b))))
  rintro ⟨a,h⟩
  by_cases e : x = a
  · exact h ⟨x,ir _,fun ⟨_,_,v,_⟩ => v e⟩
  · exact h ⟨add a x,by simp [insert_iff,e,ir],fun ⟨_,cx,_,z⟩ => z
      ⟨(insert_iff _ _ _).mpr (.inr cx),(insert_iff _ _ _).mpr (.inl rfl)⟩⟩

def T3677 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,true⟩] [],.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩] []]]]
def R3677 : Ref := ⟨.fails,T3677⟩

theorem valid3677 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3677 := by
  change ∀ n : Nat, ¬T3677.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3677,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(a = x) ∧ ¬(c ∈ᵥ b ∧ a ∈ᵥ b))))
  rintro ⟨a,h⟩
  by_cases e : x = a
  · exact h ⟨x,ir _,fun ⟨_,_,v,_⟩ => v e.symm⟩
  · exact h ⟨add a x,by simp [insert_iff,e,ir],fun ⟨_,cx,_,z⟩ => z
      ⟨(insert_iff _ _ _).mpr (.inr cx),(insert_iff _ _ _).mpr (.inl rfl)⟩⟩

def refsB : List Ref := [R3286,R3290,R3304,R3312,R3319,R3321,R3325,R3329,R3330,R3377,R3433,R3449,R3509,R3662,R3663,R3664,R3665,R3666,R3675,R3676,R3677]
theorem refsB_checked {S : Type u} [Frame S] [Images S] [Unions S] :
    ∀ r ∈ refsB, Ref.Valid S r := by
  unfold refsB
  refine List.forall_mem_cons.mpr ⟨valid3286,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3290,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3304,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3312,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3319,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3321,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3325,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3329,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3330,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3377,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3433,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3449,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3509,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3662,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3663,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3664,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3665,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3666,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3675,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3676,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3677,?_⟩
  simp

end Rayo.Proofs
