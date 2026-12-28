import Rayo.RefTools

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples
namespace Rayo.Proofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def T9480 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [.mk 0 [⟨2,3,false⟩] []],.mk 0 [⟨1,3,false⟩] [.mk 0 [⟨2,0,false⟩,⟨3,0,false⟩] []]]]
def R9480 : Ref := ⟨.fails,T9480⟩

theorem valid9480 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R9480 := by
  change ∀ n : Nat, ¬T9480.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T9480,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ b a, ¬(∃ c, ¬(a ∈ᵥ c ∧ ¬(b ∈ᵥ x)) ∧ ¬(a ∈ᵥ x ∧ ¬(b ∈ᵥ c ∧ x ∈ᵥ c))))
  rintro ⟨b,a,h⟩
  by_cases ax : a ∈ᵥ x
  · refine h ⟨pair b x,?_,fun j => j.2 ⟨fst_p _ _,snd_p _ _⟩⟩
    rintro ⟨ha,hb⟩
    rcases pmem.mp ha with rfl|e
    · exact hb ax
    · exact ne_of_mem ax e
  · exact h ⟨zero,fun t => empty _ t.1,fun t => ax t.1⟩

def T135 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R135 : Ref := ⟨.fails,T135⟩

theorem valid135 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R135 := by
  change ∀ n : Nat, ¬T135.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T135,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  obtain ⟨b,sub,_,_,ba,_,_,xb⟩ := high x a x
  exact h ⟨b,ba,fun v => ir _ (xb.mp v),fun ⟨c,cx,z⟩ => z (sub c cx)⟩

def T1387 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩,⟨3,1,false⟩] []]]]
def R1387 : Ref := ⟨.fails,T1387⟩

theorem valid1387 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1387 := by
  change ∀ n : Nat, ¬T1387.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1387,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(a ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ a ∈ᵥ c ∧ ¬(c ∈ᵥ b ∧ x ∈ᵥ b))))
  rintro ⟨a,h⟩
  refine h ⟨erase (succ x) a,by simp,?_⟩
  rintro ⟨c,cx,ac,z⟩
  exact z ⟨erased.mpr ⟨ins.mpr (.inr cx),(ne_of_mem ac).symm⟩,
    erased.mpr ⟨step _,(path_ne (.tail (.single ac) cx)).symm⟩⟩

def T1388 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨3,2,false⟩] [.mk 0 [⟨0,1,false⟩,⟨3,1,false⟩] []]]]
def R1388 : Ref := ⟨.fails,T1388⟩

theorem valid1388 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1388 := by
  change ∀ n : Nat, ¬T1388.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1388,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(a ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ x ∧ x ∈ᵥ a ∧ ¬(c ∈ᵥ b ∧ x ∈ᵥ b))))
  rintro ⟨a,h⟩
  refine h ⟨erase (succ x) a,by simp,?_⟩
  rintro ⟨c,cx,xa,z⟩
  exact z ⟨erased.mpr ⟨ins.mpr (.inr cx),path_ne (.tail (.single cx) xa)⟩,
    erased.mpr ⟨step _,ne_of_mem xa⟩⟩

def T1390 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩] []]]]
def R1390 : Ref := ⟨.fails,T1390⟩

theorem valid1390 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1390 := by
  change ∀ n : Nat, ¬T1390.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1390,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ b) ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c ∈ᵥ b ∧ a ∈ᵥ b))))
  rintro ⟨a,h⟩
  refine h ⟨erase (succ a) x,by simp,?_⟩
  rintro ⟨c,ca,xc,z⟩
  exact z ⟨erased.mpr ⟨ins.mpr (.inr ca),(ne_of_mem xc).symm⟩,
    erased.mpr ⟨step _,(path_ne (.tail (.single xc) ca)).symm⟩⟩

def T1395 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩,⟨0,3,false⟩] []]]]
def R1395 : Ref := ⟨.fails,T1395⟩

theorem valid1395 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1395 := by
  change ∀ n : Nat, ¬T1395.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1395,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a ∧ b ∈ᵥ x) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ c ∈ᵥ x))))
  rintro ⟨a,h⟩
  exact h ⟨select a (· ∈ᵥ x),fun t => ir _ (sel.mpr t),fun ⟨_,v,z⟩ => z (sel.mp v)⟩

def T1502 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩] [.mk 0 [⟨1,2,false⟩,⟨1,3,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]]
def R1502 : Ref := ⟨.fails,T1502⟩

theorem valid1502 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1502 := by
  change ∀ n : Nat, ¬T1502.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1502,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ c ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ b ∈ᵥ x ∧ ¬(c ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ a ∧ t ∈ᵥ x
  · obtain ⟨b,ba,bx,d⟩ := first_in (n+2) e
    exact h ⟨b,fun ⟨c,ca,_,z⟩ => z ⟨ba,bx,fun cb => d c cb ca⟩⟩
  · exact h ⟨zero,fun ⟨c,ca,cx,_⟩ => e ⟨c,ca,cx⟩⟩

def T1503 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩] [.mk 0 [⟨1,2,false⟩,⟨1,3,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]
def R1503 : Ref := ⟨.fails,T1503⟩

theorem valid1503 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1503 := by
  change ∀ n : Nat, ¬T1503.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1503,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ c ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ b ∈ᵥ x ∧ ¬(b ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ x ∧ t ∈ᵥ a
  · obtain ⟨b,bx,ba,d⟩ := num_max (p := fun t => t ∈ᵥ a) (n+2) e
    exact h ⟨b,fun ⟨c,ca,cx,z⟩ => z ⟨ba,bx,d c cx ca⟩⟩
  · exact h ⟨zero,fun ⟨c,ca,cx,_⟩ => e ⟨c,cx,ca⟩⟩

def T1526 : Block := .mk 1 [] [.mk 1 [⟨2,0,false⟩] [.mk 0 [⟨1,0,false⟩,⟨2,1,false⟩] [],.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]
def R1526 : Ref := ⟨.fails,T1526⟩

theorem valid1526 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1526 := by
  change ∀ n : Nat, ¬T1526.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1526,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, x ∈ᵥ b ∧ ¬(a ∈ᵥ b ∧ x ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(c ∈ᵥ b))))
  rintro ⟨a,h⟩
  refine h ⟨succ x,step _,?_,fun ⟨_,cx,z⟩ => z (ins.mpr (.inr cx))⟩
  rintro ⟨ax,xa⟩
  rcases ins.mp ax with e|m
  · exact ne_of_mem xa e.symm
  · exact cycle xa m

def T1558 : Block := .mk 1 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,1,false⟩] [.mk 0 [⟨3,1,false⟩] []]]]]
def R1558 : Ref := ⟨.fails,T1558⟩

theorem valid1558 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1558 := by
  change ∀ n : Nat, ¬T1558.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1558,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, a ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(c ∈ᵥ b ∧ ¬(x ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : a = x
  · subst a
    exact h ⟨sing x,self_s _,fun ⟨_,cx,xc,_⟩ => cycle cx xc⟩
  · exact h ⟨erase (succ a) x,erased.mpr ⟨step _,e⟩,
      fun ⟨_,ca,xc,z⟩ => z ⟨erased.mpr ⟨ins.mpr (.inr ca),(ne_of_mem xc).symm⟩,by simp⟩⟩

def T1559 : Block := .mk 1 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨1,3,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]]
def R1559 : Ref := ⟨.fails,T1559⟩

theorem valid1559 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1559 := by
  change ∀ n : Nat, ¬T1559.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1559,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, a ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ x ∧ a ∈ᵥ c ∧ ¬(b ∈ᵥ x ∧ ¬(c ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ x ∧ a ∈ᵥ t
  · obtain ⟨t,ht⟩ := e
    obtain ⟨b,⟨bx,ab⟩,d⟩ := minimal (fun t => t ∈ᵥ x ∧ a ∈ᵥ t) t ht
    exact h ⟨b,ab,fun ⟨c,cx,ac,z⟩ => z ⟨bx,fun cb => d c (.single cb) ⟨cx,ac⟩⟩⟩
  · exact h ⟨sing a,self_s _,fun ⟨c,cx,ac,_⟩ => e ⟨c,cx,ac⟩⟩

def T1560 : Block := .mk 1 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨1,3,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]
def R1560 : Ref := ⟨.fails,T1560⟩

theorem valid1560 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1560 := by
  change ∀ n : Nat, ¬T1560.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1560,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, a ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ x ∧ a ∈ᵥ c ∧ ¬(b ∈ᵥ x ∧ ¬(b ∈ᵥ c)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ x ∧ a ∈ᵥ t
  · obtain ⟨b,bx,ab,d⟩ := num_max (p := fun t => a ∈ᵥ t) (n+2) e
    exact h ⟨b,ab,fun ⟨c,cx,ac,z⟩ => z ⟨bx,d c cx ac⟩⟩
  · exact h ⟨sing a,self_s _,fun ⟨c,cx,ac,_⟩ => e ⟨c,cx,ac⟩⟩

def T1565 : Block := .mk 1 [] [.mk 1 [⟨2,0,false⟩] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,1,false⟩] []]]]]
def R1565 : Ref := ⟨.fails,T1565⟩

theorem valid1565 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1565 := by
  change ∀ n : Nat, ¬T1565.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1565,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(b ∈ᵥ a ∧ ¬(c ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : ∃ t, t ∈ᵥ a ∧ x ∈ᵥ t
  · obtain ⟨t,ht⟩ := e
    obtain ⟨b,⟨ba,xb⟩,d⟩ := minimal (fun t => t ∈ᵥ a ∧ x ∈ᵥ t) t ht
    exact h ⟨b,xb,fun ⟨c,ca,xc,z⟩ => z ⟨ba,fun cb => d c (.single cb) ⟨ca,xc⟩⟩⟩
  · exact h ⟨sing x,self_s _,fun ⟨c,ca,xc,_⟩ => e ⟨c,ca,xc⟩⟩

def T1566 : Block := .mk 1 [] [.mk 1 [⟨2,0,false⟩] [.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] [.mk 0 [⟨0,1,false⟩] [.mk 0 [⟨2,1,false⟩] []]]]]
def R1566 : Ref := ⟨.fails,T1566⟩

theorem valid1566 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1566 := by
  change ∀ n : Nat, ¬T1566.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1566,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ x ∧ a ∈ᵥ c ∧ ¬(c ∈ᵥ b ∧ ¬(a ∈ᵥ b)))))
  rintro ⟨a,h⟩
  by_cases e : x = a
  · subst a
    exact h ⟨sing x,self_s _,fun ⟨_,cx,xc,_⟩ => cycle cx xc⟩
  · exact h ⟨erase (succ x) a,erased.mpr ⟨step _,e⟩,
      fun ⟨_,cx,ac,z⟩ => z ⟨erased.mpr ⟨ins.mpr (.inr cx),(ne_of_mem ac).symm⟩,by simp⟩⟩

def refsA : List Ref := [R9480,R135,R1387,R1388,R1390,R1395,R1502,R1503,R1526,R1558,R1559,R1560,R1565,R1566]
theorem refsA_checked {S : Type u} [Frame S] [Images S] [Unions S] :
    ∀ r ∈ refsA, Ref.Valid S r := by
  unfold refsA
  refine List.forall_mem_cons.mpr ⟨valid9480,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid135,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1387,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1388,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1390,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1395,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1502,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1503,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1526,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1558,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1559,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1560,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1565,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1566,?_⟩
  simp

end Rayo.Proofs
