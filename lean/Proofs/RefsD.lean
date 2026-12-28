import Rayo.RefTools

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples
namespace Rayo.Proofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def T2476 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩,⟨3,1,false⟩] []]]]]
def R2476 : Ref := ⟨.emptySet,T2476⟩

theorem valid2476 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2476 := by
  let x : S := zero
  change T2476.holds x
  rw [←Block.form_holds]
  simp only [T2476,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(a ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c ∈ᵥ b ∧ x ∈ᵥ b))))
  rintro ⟨a,h⟩
  refine h ⟨erase (add x a) a,by simp,?_⟩
  rintro ⟨c,ca,xc,z⟩
  exact z ⟨erased.mpr ⟨(insert_iff _ _ _).mpr (.inr ca),ne_of_mem ca⟩,
    erased.mpr ⟨(insert_iff _ _ _).mpr (.inl rfl),path_ne (.tail (.single xc) ca)⟩⟩

def T2479 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩] []]]]]
def R2479 : Ref := ⟨.emptySet,T2479⟩

theorem valid2479 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2479 := by
  let x : S := zero
  change T2479.holds x
  rw [←Block.form_holds]
  simp only [T2479,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c ∈ᵥ b ∧ a ∈ᵥ b))))
  rintro ⟨a,h⟩
  refine h ⟨erase (succ a) x,by simp,?_⟩
  rintro ⟨c,ca,xc,z⟩
  exact z ⟨erased.mpr ⟨ins.mpr (.inr ca),(ne_of_mem xc).symm⟩,
    erased.mpr ⟨step _,(path_ne (.tail (.single xc) ca)).symm⟩⟩

def T2613 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [⟨2,0,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨0,1,false⟩] [.mk 0 [⟨2,1,false⟩,⟨3,0,false⟩] []]]]]]
def R2613 : Ref := ⟨.emptySet,T2613⟩

theorem valid2613 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2613 := by
  let x : S := zero
  change T2613.holds x
  rw [←Block.form_holds]
  simp only [T2613,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(c ∈ᵥ b ∧ ¬(a ∈ᵥ b ∧ x ∈ᵥ c)))))
  rintro ⟨a,h⟩
  refine h ⟨add x a,(insert_iff _ _ _).mpr (.inl rfl),?_⟩
  rintro ⟨c,ca,z⟩
  refine z ⟨(insert_iff _ _ _).mpr (.inr ca),?_⟩
  rintro ⟨ab,xc⟩
  rcases (insert_iff _ _ _).mp ab with e|e
  · exact path_ne (.tail (.single xc) ca) e.symm
  · exact ir _ e

def T2630 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩] [.mk 0 [⟨3,1,false⟩] []]]]]]
def R2630 : Ref := ⟨.emptySet,T2630⟩

theorem valid2630 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2630 := by
  let x : S := zero
  change T2630.holds x
  rw [←Block.form_holds]
  simp only [T2630,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, a ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c ∈ᵥ b ∧ ¬(x ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : a = x
  · subst a
    exact h ⟨sing x,self_s _,fun ⟨_,cx,xc,_⟩ => cycle cx xc⟩
  · exact h ⟨erase (succ a) x,erased.mpr ⟨step _,e⟩,
      fun ⟨_,ca,xc,z⟩ => z ⟨erased.mpr ⟨ins.mpr (.inr ca),(ne_of_mem xc).symm⟩,by simp⟩⟩

def T2633 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [⟨2,0,false⟩] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]]]
def R2633 : Ref := ⟨.emptySet,T2633⟩

theorem valid2633 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2633 := by
  let x : S := zero
  change T2633.holds x
  rw [←Block.form_holds]
  simp only [T2633,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(b ∈ᵥ a ∧ ¬(c ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ a ∧ x ∈ᵥ t
  · obtain ⟨t,ht⟩ := e
    obtain ⟨b,⟨ba,xb⟩,d⟩ := minimal (fun t => t ∈ᵥ a ∧ x ∈ᵥ t) t ht
    exact h ⟨b,xb,fun ⟨c,ca,xc,z⟩ => z ⟨ba,fun cb => d c (.single cb) ⟨ca,xc⟩⟩⟩
  · exact h ⟨sing x,self_s _,fun ⟨c,ca,xc,_⟩ => e ⟨c,ca,xc⟩⟩

def T377 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] []]]]]
def R377 : Ref := ⟨.pairless,T377⟩

theorem valid377 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R377 := by
  let x : S := sing (sing zero)
  change T377.holds x
  rw [←Block.form_holds]
  simp only [T377,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a))))
  rintro ⟨a,h⟩
  obtain ⟨b,ba,xb,s⟩ := escape (gap_two (S := S)) a
  exact h ⟨b,ba,xb,fun ⟨_,cb,z⟩ => z (s _ cb)⟩

def T389 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨3,0,false⟩] []]]]]]
def R389 : Ref := ⟨.pairless,T389⟩

theorem valid389 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R389 := by
  let x : S := sing (sing zero)
  change T389.holds x
  rw [←Block.form_holds]
  simp only [T389,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ ¬(x ∈ᵥ c)))))
  rintro ⟨a,h⟩
  let t := select a (fun c => ¬x ∈ᵥ c)
  obtain ⟨b,bt,xb,s⟩ := escape (gap_two (S := S)) t
  exact h ⟨b,fun ba => bt (sel.mpr ⟨ba,xb⟩),fun ⟨_,cb,z⟩ => z (sel.mp (s _ cb))⟩

def T1304 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨0,1,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨2,0,false⟩] []]]
def R1304 : Ref := ⟨.fails,T1304⟩

theorem valid1304 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1304 := by
  change ∀ n : Nat, ¬T1304.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1304,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ x ∧ ¬(b ∈ᵥ a)) ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c)))
  intro h
  refine h ⟨succ x,step _,fun ⟨_,bx,z⟩ => z (ins.mpr (.inr bx)),?_⟩
  rintro ⟨c,ca,xc⟩
  exact (ins.mp ca).elim (ne_of_mem xc).symm (cycle xc)

def T1314 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 2 [⟨0,3,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩,⟨3,1,false⟩] []]]]]
def R1314 : Ref := ⟨.fails,T1314⟩

theorem valid1314 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1314 := by
  change ∀ n : Nat, ¬T1314.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1314,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, x ∈ᵥ a ∧ ¬(∃ c b, b ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ x ∈ᵥ c)))))
  intro h
  refine h ⟨succ x,step _,?_⟩
  rintro ⟨c,b,bx,z⟩
  exact z ⟨ins.mpr (.inr bx),fun ⟨ca,xc⟩ => (ins.mp ca).elim (ne_of_mem xc).symm (cycle xc)⟩

def T1316 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨3,0,false⟩] []]]]]
def R1316 : Ref := ⟨.fails,T1316⟩

theorem valid1316 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1316 := by
  change ∀ n : Nat, ¬T1316.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1316,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, x ∈ᵥ a ∧ ¬(∃ c b, b ∈ᵥ c ∧ c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(x ∈ᵥ b)))))
  intro h
  refine h ⟨succ x,step _,?_⟩
  rintro ⟨c,b,bc,ca,z⟩
  have ba := transitive (n+3) bc ca
  exact z ⟨ba,fun xb => (ins.mp ba).elim (ne_of_mem xb).symm (cycle xb)⟩

def T1317 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨3,1,false⟩] []]]]]
def R1317 : Ref := ⟨.fails,T1317⟩

theorem valid1317 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1317 := by
  change ∀ n : Nat, ¬T1317.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1317,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, x ∈ᵥ a ∧ ¬(∃ c b, b ∈ᵥ c ∧ c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(x ∈ᵥ c)))))
  intro h
  refine h ⟨succ x,step _,?_⟩
  rintro ⟨c,b,bc,ca,z⟩
  exact z ⟨transitive (n+3) bc ca,fun xc => (ins.mp ca).elim (ne_of_mem xc).symm (cycle xc)⟩

def T1319 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 2 [⟨0,2,false⟩,⟨1,0,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨3,0,false⟩] []]]]]
def R1319 : Ref := ⟨.fails,T1319⟩

theorem valid1319 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1319 := by
  change ∀ n : Nat, ¬T1319.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1319,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, x ∈ᵥ a ∧ ¬(∃ c b, b ∈ᵥ a ∧ c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ ¬(x ∈ᵥ b)))))
  intro h
  refine h ⟨succ x,step _,?_⟩
  rintro ⟨c,b,ba,cb,z⟩
  exact z ⟨transitive (n+3) cb ba,fun xb => (ins.mp ba).elim (ne_of_mem xb).symm (cycle xb)⟩

def T1320 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 2 [⟨0,2,false⟩,⟨1,0,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨3,1,false⟩] []]]]]
def R1320 : Ref := ⟨.fails,T1320⟩

theorem valid1320 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1320 := by
  change ∀ n : Nat, ¬T1320.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1320,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, x ∈ᵥ a ∧ ¬(∃ c b, b ∈ᵥ a ∧ c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ ¬(x ∈ᵥ c)))))
  intro h
  refine h ⟨succ x,step _,?_⟩
  rintro ⟨c,b,ba,cb,z⟩
  have ca := transitive (n+3) cb ba
  exact z ⟨ca,fun xc => (ins.mp ca).elim (ne_of_mem xc).symm (cycle xc)⟩

def T1336 : Block := .mk 0 [] [.mk 2 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩,⟨3,0,false⟩] []]]]
def R1336 : Ref := ⟨.fails,T1336⟩

theorem valid1336 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1336 := by
  change ∀ n : Nat, ¬T1336.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1336,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ b a, a ∈ᵥ b ∧ ¬(a ∈ᵥ x) ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(c ∈ᵥ b ∧ x ∈ᵥ c))))
  intro h
  let a := sing (sing x)
  refine h ⟨succ a,a,step _,no_three (self_s x) (self_s _),?_⟩
  rintro ⟨c,ca,z⟩
  exact z ⟨ins.mpr (.inr ca),(smem.mp ca).symm ▸ self_s x⟩

def T2924 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨2,0,false⟩] [],.mk 0 [⟨2,1,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩] []]]]
def R2924 : Ref := ⟨.fails,T2924⟩

theorem valid2924 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2924 := by
  change ∀ n : Nat, ¬T2924.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T2924,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ b a, ¬(x ∈ᵥ a) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(c ∈ᵥ a ∧ a ∈ᵥ b))))
  intro h
  obtain ⟨a,s,ne,_,_,_,u,_⟩ := high x x x
  exact h ⟨sing a,a,fun v => ir _ (u.mp v),fun v => ne (smem.mp v).symm,
    fun ⟨c,cx,z⟩ => z ⟨s c cx,self_s _⟩⟩

def T2925 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨2,0,false⟩] [],.mk 0 [⟨2,1,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨0,2,false⟩,⟨2,1,false⟩] []]]]
def R2925 : Ref := ⟨.fails,T2925⟩

theorem valid2925 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2925 := by
  change ∀ n : Nat, ¬T2925.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T2925,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ b a, ¬(x ∈ᵥ a) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(c ∈ᵥ b ∧ b ∈ᵥ a))))
  intro h
  obtain ⟨b,s,ne,_,_,_,u,_⟩ := high x x x
  exact h ⟨b,sing b,fun v => ne (smem.mp v).symm,fun v => ir _ (u.mp v),
    fun ⟨c,cx,z⟩ => z ⟨s c cx,self_s _⟩⟩

def T3067 : Block := .mk 0 [] [.mk 2 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] [],.mk 0 [⟨2,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] []]]]
def R3067 : Ref := ⟨.fails,T3067⟩

theorem valid3067 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3067 := by
  change ∀ n : Nat, ¬T3067.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3067,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ b a, a ∈ᵥ b ∧ ¬(a ∈ᵥ x) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(c ∈ᵥ b))))
  intro h
  obtain ⟨a,s,ne,ax⟩ := gap_num (S := S) n
  exact h ⟨succ a,a,step _,ax,fun v => (ins.mp v).elim (Ne.symm ne) (fun xa => ir x (s _ xa)),
    fun ⟨_,ca,z⟩ => z (ins.mpr (.inr ca))⟩

def T3071 : Block := .mk 0 [] [.mk 2 [⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,1,true⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩] []]]]
def R3071 : Ref := ⟨.fails,T3071⟩

theorem valid3071 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R3071 := by
  change ∀ n : Nat, ¬T3071.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T3071,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ b a, x ∈ᵥ a ∧ ¬(a ∈ᵥ b) ∧ ¬(a = b) ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(c ∈ᵥ b))))
  intro h
  have nzx : x ≠ zero := nz n
  refine h ⟨pair x zero,sing x,self_s _,?_,?_,?_⟩
  · exact fun v => (pmem.mp v).elim (apart x).symm (fun e => empty x (e ▸ self_s x))
  · intro e
    have z : zero ∈ᵥ sing x := e.symm ▸ snd_p x zero
    exact nzx (smem.mp z).symm
  · exact fun ⟨c,v,z⟩ => z (pmem.mpr (.inl (smem.mp v)))

def refsD : List Ref := [R2476,R2479,R2613,R2630,R2633,R377,R389,R1304,R1314,R1316,R1317,R1319,R1320,R1336,R2924,R2925,R3067,R3071]
theorem refsD_checked {S : Type u} [Frame S] [Images S] [Unions S] :
    ∀ r ∈ refsD, Ref.Valid S r := by
  unfold refsD
  refine List.forall_mem_cons.mpr ⟨valid2476,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2479,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2613,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2630,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2633,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid377,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid389,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1304,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1314,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1316,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1317,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1319,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1320,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1336,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2924,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2925,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3067,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid3071,?_⟩
  simp

end Rayo.Proofs
