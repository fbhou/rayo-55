import Rayo.RefTools

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples
namespace Rayo.Proofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def T338 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,true⟩] [],.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,false⟩] []]]]]
def R338 : Ref := ⟨.fails,T338⟩

theorem valid338 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R338 := by
  change ∀ n : Nat, ¬T338.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T338,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(a = x) ∧ ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ x)))))
  intro h
  obtain ⟨a,t,_⟩ := limit_exists [x]
  refine h ⟨a,(ne_of_mem (lim_num t (n+2))).symm,?_⟩
  rintro ⟨b,nb,v⟩
  exact nb (lim_sub t (n+2) (filter_none _ v))

def T352 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]]
def R352 : Ref := ⟨.fails,T352⟩

theorem valid352 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R352 := by
  change ∀ n : Nat, ¬T352.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T352,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(x ∈ᵥ a) ∧ ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c))))))
  intro h
  let a := orbit (zero : S) sing
  refine h ⟨a,fun hx => (avoid_orbit n hx).1 rfl,?_⟩
  rintro ⟨b,v⟩
  by_cases ba : b ∈ᵥ a
  · exact v ⟨sing b,next_in ba,fun t => t.2 (self_s _)⟩
  · exact v ⟨zero,start_in _ _,fun t => ba t.1⟩

def T379 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,false⟩] [],.mk 0 [⟨0,3,true⟩] []]]]]
def R379 : Ref := ⟨.fails,T379⟩

theorem valid379 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R379 := by
  change ∀ n : Nat, ¬T379.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T379,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ x) ∧ ¬(c = x)))))
  intro h
  obtain ⟨a,t,_⟩ := limit_exists [x]
  refine h ⟨a,?_⟩
  rintro ⟨b,nb,v⟩
  apply nb
  apply lim_sub t (n+3)
  intro c cb
  by_cases z : c = x
  · exact ins.mpr (.inl z)
  · exact ins.mpr (.inr (Classical.byContradiction fun nc => v ⟨c,cb,nc,z⟩))

def T443 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨3,0,false⟩] [],.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]]
def R443 : Ref := ⟨.fails,T443⟩

theorem valid443 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R443 := by
  change ∀ n : Nat, ¬T443.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T443,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(x ∈ᵥ c) ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c))))))
  intro h
  let a := orbit (zero : S) sing
  refine h ⟨a,?_⟩
  rintro ⟨b,v⟩
  by_cases ba : b ∈ᵥ a
  · exact v ⟨sing b,next_in ba,(avoid_orbit n (next_in ba)).2,fun t => t.2 (self_s _)⟩
  · exact v ⟨zero,start_in _ _,empty _,fun t => ba t.1⟩

def T454 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩] [.mk 0 [⟨3,1,false⟩] []]]]]]]
def R454 : Ref := ⟨.fails,T454⟩

theorem valid454 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R454 := by
  change ∀ n : Nat, ¬T454.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T454,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ ¬(x ∈ᵥ b)))))))
  intro h
  let a := orbit (zero : S) sing
  refine h ⟨a,?_⟩
  rintro ⟨b,v⟩
  by_cases ba : b ∈ᵥ a
  · exact v ⟨sing b,next_in ba,fun t => t.2 ⟨self_s _,(avoid_orbit n ba).2⟩⟩
  · exact v ⟨zero,start_in _ _,fun t => ba t.1⟩

def T789 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,2,false⟩,⟨1,0,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]]
def R789 : Ref := ⟨.fails,T789⟩

theorem valid789 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R789 := by
  change ∀ n : Nat, ¬T789.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T789,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(c ∈ᵥ a ∧ b ∈ᵥ c)) ∧ ¬(c = x)))))
  intro h
  let d := pair zero (sing x)
  refine h ⟨sing d,?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨d,fun t => t.2 ⟨self_s _,hb⟩,pair_distinct _⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T790 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,2,false⟩,⟨1,2,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]]
def R790 : Ref := ⟨.fails,T790⟩

theorem valid790 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R790 := by
  change ∀ n : Nat, ¬T790.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T790,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(c ∈ᵥ a ∧ b ∈ᵥ a)) ∧ ¬(c = x)))))
  intro h
  refine h ⟨pair zero (sing x),?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨zero,fun t => t.2 ⟨fst_p _ _,hb⟩,(nz _).symm⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T792 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,2,true⟩,⟨1,0,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]]
def R792 : Ref := ⟨.fails,T792⟩

theorem valid792 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R792 := by
  change ∀ n : Nat, ¬T792.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T792,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(c = a ∧ b ∈ᵥ c)) ∧ ¬(c = x)))))
  intro h
  let d := pair zero (sing x)
  refine h ⟨d,?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨d,fun t => t.2 ⟨rfl,hb⟩,pair_distinct _⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T795 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,3,true⟩,⟨1,2,false⟩] []],.mk 0 [⟨0,3,false⟩] []]]]]
def R795 : Ref := ⟨.fails,T795⟩

theorem valid795 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R795 := by
  change ∀ n : Nat, ¬T795.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T795,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(c = x ∧ b ∈ᵥ a)) ∧ ¬(c ∈ᵥ x)))))
  intro h
  obtain ⟨a,t,_⟩ := limit_exists [x]
  refine h ⟨a,?_⟩
  rintro ⟨b,v⟩
  by_cases e : ∃ c, c ∈ᵥ b ∧ ¬ c ∈ᵥ x
  · obtain ⟨c,hc,nc⟩ := e
    exact v ⟨c,fun z => z.1 hc,nc⟩
  · exact v ⟨x,fun z => z.2 ⟨rfl,lim_sub t (n+2) (filter_none _ e)⟩,ir _⟩

def T799 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩,⟨2,0,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]]
def R799 : Ref := ⟨.fails,T799⟩

theorem valid799 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R799 := by
  change ∀ n : Nat, ¬T799.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T799,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a ∧ a ∈ᵥ c)) ∧ ¬(c = x)))))
  intro h
  let d := pair zero (sing x)
  refine h ⟨d,?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨sing d,fun t => t.2 ⟨hb,self_s _⟩,(not_single n _).symm⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T800 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩,⟨3,0,false⟩] []],.mk 0 [⟨0,3,false⟩] []]]]]
def R800 : Ref := ⟨.fails,T800⟩

theorem valid800 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R800 := by
  change ∀ n : Nat, ¬T800.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T800,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a ∧ x ∈ᵥ c)) ∧ ¬(c ∈ᵥ x)))))
  intro h
  obtain ⟨a,t,_⟩ := limit_exists [x]
  refine h ⟨a,?_⟩
  rintro ⟨b,v⟩
  by_cases e : ∃ c, c ∈ᵥ b ∧ ¬ c ∈ᵥ x
  · obtain ⟨c,hc,nc⟩ := e
    exact v ⟨c,fun z => z.1 hc,nc⟩
  · exact v ⟨sing x,fun z => z.2 ⟨lim_sub t (n+2) (filter_none _ e),self_s _⟩,cycle (self_s _)⟩

def T801 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩,⟨3,0,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]]
def R801 : Ref := ⟨.fails,T801⟩

theorem valid801 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R801 := by
  change ∀ n : Nat, ¬T801.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T801,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a ∧ x ∈ᵥ c)) ∧ ¬(c = x)))))
  intro h
  refine h ⟨pair zero (sing x),?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨sing x,fun t => t.2 ⟨hb,self_s _⟩,(apart _).symm⟩
  · exact v ⟨c,fun t => t.1 hc,ne⟩

def T823 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] []],.mk 0 [⟨0,1,true⟩,⟨0,2,false⟩] []]]]]]
def R823 : Ref := ⟨.fails,T823⟩

theorem valid823 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R823 := by
  change ∀ n : Nat, ¬T823.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T823,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(c ∈ᵥ b ∧ ¬(c = x)) ∧ ¬(c = b ∧ c ∈ᵥ a))))))
  intro h
  refine h ⟨pair zero (sing x),?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨b,fun t => t.2 ⟨rfl,hb⟩⟩
  · exact v ⟨c,fun t => t.1 ⟨hc,ne⟩⟩

def T841 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨3,2,false⟩] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,2,false⟩] []],.mk 0 [⟨0,3,true⟩] []]]]]
def R841 : Ref := ⟨.fails,T841⟩

theorem valid841 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R841 := by
  change ∀ n : Nat, ¬T841.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T841,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, x ∈ᵥ a ∧ ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a)) ∧ ¬(c = x)))))
  intro h
  let a := add x (pair zero (sing x))
  have xa : x ∈ᵥ a := (insert_iff _ _ _).mpr (.inl rfl)
  refine h ⟨a,?_⟩
  rintro ⟨b,v⟩
  rcases pair_bound x b with hb|⟨c,hc,ne⟩
  · exact v ⟨zero,xa,fun t => t.2 ((insert_iff _ _ _).mpr (.inr hb)),(nz n).symm⟩
  · exact v ⟨c,xa,fun t => t.1 hc,ne⟩

def T846 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [] [.mk 0 [⟨1,0,false⟩] [],.mk 0 [⟨0,3,true⟩] [.mk 0 [⟨1,2,false⟩] []]]]]]]
def R846 : Ref := ⟨.fails,T846⟩

theorem valid846 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R846 := by
  change ∀ n : Nat, ¬T846.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T846,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(¬(b ∈ᵥ c) ∧ ¬(c = x ∧ ¬(b ∈ᵥ a)))))))
  intro h
  let a := orbit x sing
  refine h ⟨a,?_⟩
  rintro ⟨b,v⟩
  by_cases ba : b ∈ᵥ a
  · exact v ⟨sing b,next_in ba,fun t => t.1 (self_s _)⟩
  · exact v ⟨x,start_in _ _,fun t => t.2 ⟨rfl,ba⟩⟩

def T853 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨3,0,false⟩] [.mk 0 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] []]]]]]]
def R853 : Ref := ⟨.fails,T853⟩

theorem valid853 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R853 := by
  change ∀ n : Nat, ¬T853.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T853,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, x ∈ᵥ c ∧ ¬(¬(c ∈ᵥ b) ∧ ¬(c ∈ᵥ a ∧ ¬(b ∈ᵥ a)))))))
  intro h
  let d := pair x (sing x)
  refine h ⟨sing d,?_⟩
  rintro ⟨b,v⟩
  by_cases ba : b ∈ᵥ sing d
  · obtain rfl := smem.mp ba
    exact v ⟨sing x,self_s _,fun t => t.1 (snd_p _ _)⟩
  · exact v ⟨d,fst_p _ _,fun t => t.2 ⟨self_s _,ba⟩⟩

def T1309 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] [.mk 0 [⟨1,3,false⟩] []]]]]
def R1309 : Ref := ⟨.fails,T1309⟩

theorem valid1309 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R1309 := by
  change ∀ n : Nat, ¬T1309.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T1309,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ b ∈ᵥ c ∧ ¬(b ∈ᵥ x)))))
  intro h
  refine h ⟨orbit x sing,start_in _ _,?_⟩
  exact fun ⟨b,ba,v⟩ => v ⟨sing b,next_in ba,self_s _,no_back n ba⟩

def T2296 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] []]]]
def R2296 : Ref := ⟨.fails,T2296⟩

theorem valid2296 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2296 := by
  change ∀ n : Nat, ¬T2296.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T2296,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(a ∈ᵥ x) ∧ ¬(x ∈ᵥ a) ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ b ∈ᵥ c))))
  intro h
  obtain ⟨a,ax,xa,u⟩ := clean_orbit (S := S) n
  exact h ⟨a,ax,xa,fun ⟨b,ba,v⟩ => v ⟨sing b,(u b ba).1,self_s _⟩⟩

def T2353 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] [.mk 0 [⟨3,0,false⟩] []]]]]
def R2353 : Ref := ⟨.fails,T2353⟩

theorem valid2353 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2353 := by
  change ∀ n : Nat, ¬T2353.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T2353,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(a ∈ᵥ x) ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ b ∈ᵥ c ∧ ¬(x ∈ᵥ c)))))
  intro h
  obtain ⟨a,ax,xa,u⟩ := clean_orbit (S := S) n
  exact h ⟨a,ax,fun ⟨b,ba,v⟩ => v ⟨sing b,(u b ba).1,self_s _,(u _ (u b ba).1).2⟩⟩

def T2354 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] [.mk 0 [⟨3,1,false⟩] []]]]]
def R2354 : Ref := ⟨.fails,T2354⟩

theorem valid2354 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2354 := by
  change ∀ n : Nat, ¬T2354.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T2354,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(a ∈ᵥ x) ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ b ∈ᵥ c ∧ ¬(x ∈ᵥ b)))))
  intro h
  obtain ⟨a,ax,_,u⟩ := clean_orbit (S := S) n
  exact h ⟨a,ax,fun ⟨b,ba,v⟩ => v ⟨sing b,(u b ba).1,self_s _,(u b ba).2⟩⟩

def T2373 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨1,0,false⟩] [],.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] [.mk 0 [⟨3,0,false⟩] []]]]]
def R2373 : Ref := ⟨.fails,T2373⟩

theorem valid2373 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2373 := by
  change ∀ n : Nat, ¬T2373.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T2373,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(x ∈ᵥ a) ∧ ¬(∃ b, b ∈ᵥ x ∧ ¬(∃ c, c ∈ᵥ a ∧ b ∈ᵥ c ∧ ¬(x ∈ᵥ c)))))
  intro h
  refine h ⟨image sing x,?_,?_⟩
  · intro e
    obtain ⟨b,_,eq⟩ := in_image.mp e
    exact not_single n b eq
  · rintro ⟨b,bx,v⟩
    exact v ⟨sing b,in_image.mpr ⟨b,bx,rfl⟩,self_s _,fun m => ne_of_mem bx (smem.mp m).symm⟩

def T2570 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨3,0,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨1,0,false⟩,⟨3,1,false⟩] []]]]]]
def R2570 : Ref := ⟨.fails,T2570⟩

theorem valid2570 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2570 := by
  change ∀ n : Nat, ¬T2570.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T2570,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ x ∈ᵥ c ∧ ¬(b ∈ᵥ a ∧ ¬(b ∈ᵥ c ∧ x ∈ᵥ b))))))
  intro h
  obtain ⟨a,_,ini,u⟩ := containing x
  refine h ⟨a,?_⟩
  rintro ⟨b,v⟩
  by_cases ba : b ∈ᵥ a
  · exact v ⟨pair b x,(u b ba).2,snd_p _ _,fun t => t.2 ⟨fst_p _ _,(u b ba).1⟩⟩
  · exact v ⟨sing x,ini,self_s _,fun t => ba t.1⟩

def T2580 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨1,0,false⟩,⟨3,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 0 [⟨0,2,false⟩,⟨3,0,false⟩] []]]]]]
def R2580 : Ref := ⟨.fails,T2580⟩

theorem valid2580 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2580 := by
  change ∀ n : Nat, ¬T2580.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T2580,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, ¬(∃ b, ¬(∃ c, b ∈ᵥ c ∧ x ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ x ∈ᵥ c))))))
  intro h
  obtain ⟨a,xa,u⟩ := upward x
  refine h ⟨a,?_⟩
  rintro ⟨b,v⟩
  by_cases ba : b ∈ᵥ a
  · obtain ⟨c,ca,bc,xc⟩ := u b ba
    exact v ⟨c,bc,xa,fun t => t.2 ⟨ca,xc⟩⟩
  · exact v ⟨sing b,self_s _,xa,fun t => ba t.1⟩

def T2849 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩,⟨0,3,false⟩] []]]]]
def R2849 : Ref := ⟨.fails,T2849⟩

theorem valid2849 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2849 := by
  change ∀ n : Nat, ¬T2849.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T2849,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, x ∈ᵥ a ∧ ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c ∈ᵥ a ∧ c ∈ᵥ x)))))
  intro h
  obtain ⟨a,t,_⟩ := limit_exists [x]
  refine h ⟨a,lim_num t (n+2),?_⟩
  rintro ⟨b,nb,v⟩
  exact nb (lim_sub t (n+2) (fun c cb =>
    (filter_none (fun c => c ∈ᵥ a ∧ c ∈ᵥ x) v c cb).2))

def T2879 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,3,true⟩] [.mk 0 [⟨1,2,false⟩] []]]]]]
def R2879 : Ref := ⟨.fails,T2879⟩

theorem valid2879 {S : Type u} [Frame S] [Images S] [Unions S] : Ref.Valid S R2879 := by
  change ∀ n : Nat, ¬T2879.holds (num (n+2) : S)
  intro n
  let x : S := num (n+2)
  rw [←Block.form_holds]
  simp only [T2879,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(¬(∃ a, x ∈ᵥ a ∧ ¬(∃ b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(c = x ∧ ¬(b ∈ᵥ a))))))
  intro h
  let a := pair x (sing x)
  refine h ⟨a,fst_p _ _,?_⟩
  rintro ⟨b,xb,v⟩
  rcases pair_bound x b with h|⟨c,hc,ne⟩
  · rcases pmem.mp h with rfl|rfl
    · exact empty _ xb
    · exact v ⟨x,xb,fun z => z.2 (snd_p _ _)⟩
  · exact v ⟨c,hc,fun t => ne t.1⟩

def refsE : List Ref := [R338,R352,R379,R443,R454,R789,R790,R792,R795,R799,R800,R801,R823,R841,R846,R853,R1309,R2296,R2353,R2354,R2373,R2570,R2580,R2849,R2879]
theorem refsE_checked {S : Type u} [Frame S] [Images S] [Unions S] :
    ∀ r ∈ refsE, Ref.Valid S r := by
  unfold refsE
  refine List.forall_mem_cons.mpr ⟨valid338,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid352,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid379,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid443,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid454,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid789,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid790,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid792,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid795,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid799,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid800,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid801,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid823,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid841,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid846,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid853,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid1309,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2296,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2353,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2354,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2373,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2570,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2580,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2849,?_⟩
  refine List.forall_mem_cons.mpr ⟨valid2879,?_⟩
  simp

end Rayo.Proofs
