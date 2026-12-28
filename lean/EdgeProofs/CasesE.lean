import Rayo.Edge.Helpers

open Rayo Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples Rayo.Edge Rayo.Edge.Help
namespace Rayo.BoundaryProofs
universe u
local infix:50 " ∈ᵥ " => Frame.mem
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def B1092 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩,⟨3,4,false⟩] [.mk 0 [⟨4,0,false⟩] []]]]
def E1092 : Example := ⟨.falseOnOrdinals,B1092⟩

theorem proof1092 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1092 := by
  change ∀ n : Nat, ¬B1092.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1092,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ d c, c ∈ᵥ d ∧ d ∈ᵥ b ∧ a ∈ᵥ x ∧ ¬(x ∈ᵥ c))))
  rintro ⟨a,h⟩
  by_cases ax : a ∈ᵥ x
  · let y := sing x
    let z := sing y
    refine h ⟨sing z, ?_,?_⟩
    · intro u
      exact no_path (.tail (.tail (.tail (.tail (.single (self_s x)) (self_s y)) (self_s z)) u) ax)
    · rintro ⟨d,c,cd,db,_,v⟩
      have dz : d = z := smem.mp db
      subst d
      have cy : c = y := smem.mp cd
      exact v (cy.symm ▸ (show x ∈ᵥ y from self_s _))
  · exact h ⟨a,ir _,fun ⟨_,_,_,_,m,_⟩ => ax m⟩

def B1343 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨2,1,false⟩] [.mk 0 [⟨0,1,false⟩] []],.mk 2 [⟨0,1,false⟩,⟨0,3,false⟩,⟨1,2,false⟩] []]]
def E1343 : Example := ⟨.falseOnOrdinals,B1343⟩

theorem proof1343 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1343 := by
  change ∀ n : Nat, ¬B1343.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1343,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(x ∈ᵥ a ∧ ¬(b ∈ᵥ a)) ∧ ¬(∃ d c, c ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ b)))
  rintro ⟨a,h⟩
  by_cases xa : x ∈ᵥ a
  · obtain ⟨b,ba,m⟩ := bottom (ne_iff_mem.mpr ⟨x,xa⟩)
    exact h ⟨b,fun v => v.2 ba,fun ⟨d,c,cd,ca,db⟩ => m c (.tail (.single cd) db) ca⟩
  · exact h ⟨zero,fun t => xa t.1,fun ⟨_,_,_,_,v⟩ => empty _ v⟩

def B1372 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,2,false⟩,⟨1,3,true⟩] []]]
def E1372 : Example := ⟨.falseOnOrdinals,B1372⟩

theorem proof1372 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1372 := by
  change ∀ n : Nat, ¬B1372.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1372,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a)) ∧ ¬(∃ d, d ∈ᵥ b ∧ d ∈ᵥ a ∧ b = x)))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a
    exact h ⟨zero,fun ⟨_,u,_⟩ => empty _ u,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨v,va⟩ := ne_iff_mem.mp e
  obtain ⟨b,ba,d⟩ := min_disjoint va
  exact h ⟨b,fun ⟨_,_,nb⟩ => nb ba,fun ⟨_,ub,ua,_⟩ => d _ ub ua⟩

def B1373 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,2,false⟩,⟨3,0,false⟩] []]]
def E1373 : Example := ⟨.falseOnOrdinals,B1373⟩

theorem proof1373 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1373 := by
  change ∀ n : Nat, ¬B1373.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1373,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a)) ∧ ¬(∃ d, d ∈ᵥ b ∧ d ∈ᵥ a ∧ x ∈ᵥ d)))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a
    exact h ⟨zero,fun ⟨_,u,_⟩ => empty _ u,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨v,va⟩ := ne_iff_mem.mp e
  obtain ⟨b,ba,d⟩ := min_disjoint va
  exact h ⟨b,fun ⟨_,_,nb⟩ => nb ba,fun ⟨_,ub,ua,_⟩ => d _ ub ua⟩

def B1374 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,2,false⟩,⟨3,1,false⟩] []]]
def E1374 : Example := ⟨.falseOnOrdinals,B1374⟩

theorem proof1374 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1374 := by
  change ∀ n : Nat, ¬B1374.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1374,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a)) ∧ ¬(∃ d, d ∈ᵥ b ∧ d ∈ᵥ a ∧ x ∈ᵥ b)))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a
    exact h ⟨zero,fun ⟨_,u,_⟩ => empty _ u,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨v,va⟩ := ne_iff_mem.mp e
  obtain ⟨b,ba,d⟩ := min_disjoint va
  exact h ⟨b,fun ⟨_,_,nb⟩ => nb ba,fun ⟨_,ub,ua,_⟩ => d _ ub ua⟩

def B1375 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] []],.mk 1 [⟨0,1,false⟩,⟨0,2,false⟩,⟨3,2,false⟩] []]]
def E1375 : Example := ⟨.falseOnOrdinals,B1375⟩

theorem proof1375 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1375 := by
  change ∀ n : Nat, ¬B1375.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1375,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a)) ∧ ¬(∃ d, d ∈ᵥ b ∧ d ∈ᵥ a ∧ x ∈ᵥ a)))
  rintro ⟨a,h⟩
  by_cases e : a = zero
  · subst a
    exact h ⟨zero,fun ⟨_,u,_⟩ => empty _ u,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨v,va⟩ := ne_iff_mem.mp e
  obtain ⟨b,ba,d⟩ := min_disjoint va
  exact h ⟨b,fun ⟨_,_,nb⟩ => nb ba,fun ⟨_,ub,ua,_⟩ => d _ ub ua⟩

def B1377 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] []],.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] []]]
def E1377 : Example := ⟨.falseOnOrdinals,B1377⟩

theorem proof1377 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1377 := by
  change ∀ n : Nat, ¬B1377.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1377,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a)) ∧ ¬(∃ d, d ∈ᵥ a ∧ d ∈ᵥ x ∧ x ∈ᵥ b)))
  rintro ⟨a,h⟩
  by_cases e : ∃ b, b ∈ᵥ a ∧ b ∈ᵥ x
  · obtain ⟨b,ba,bx⟩ := e
    exact h ⟨b,fun ⟨_,_,nb⟩ => nb ba,fun ⟨_,_,_,xb⟩ => cycle bx xb⟩
  by_cases hz : a = zero
  · subst a;exact h ⟨zero,fun ⟨_,u,_⟩ => empty _ u,fun ⟨_,u,_⟩ => empty _ u⟩
  obtain ⟨b,ba⟩ := ne_iff_mem.mp hz
  exact h ⟨b,fun ⟨_,_,v⟩ => v ba,fun ⟨d,da,dx,_⟩ => e ⟨d,da,dx⟩⟩

def B1378 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] []],.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨1,3,true⟩] []]]
def E1378 : Example := ⟨.falseOnOrdinals,B1378⟩

theorem proof1378 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1378 := by
  change ∀ n : Nat, ¬B1378.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1378,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a)) ∧ ¬(∃ d, d ∈ᵥ a ∧ b ∈ᵥ d ∧ b = x)))
  rintro ⟨a,h⟩
  by_cases e : ∃ b, b ∈ᵥ a ∧ b ≠ x
  · obtain ⟨b,ba,ne⟩ := e
    exact h ⟨b,fun ⟨_,_,v⟩ => v ba,fun ⟨_,_,_,u⟩ => ne u⟩
  have sub : ∀ t, t ∈ᵥ a → t = x := filter_none _ e
  refine h ⟨x,?_,?_⟩
  · exact fun ⟨c,ca,v⟩ => v (sub _ ca ▸ ca)
  · exact fun ⟨_,da,xd,_⟩ => ne_of_mem xd (sub _ da).symm

def B1525 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,1,false⟩,⟨0,3,false⟩,⟨2,4,true⟩] []]]]]
def E1525 : Example := ⟨.falseOnOrdinals,B1525⟩

theorem proof1525 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1525 := by
  change ∀ n : Nat, ¬B1525.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1525,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ c ∧ d ∈ᵥ a ∧ b = x)))))
  rintro ⟨a,h⟩
  obtain ⟨⟨b,ba⟩,f⟩ := within_set h
  obtain ⟨c,ca,d,dc,da,_⟩ := f b ba
  have cx := (f c ca).choose_spec.2.choose_spec.2.2
  have dx := (f d da).choose_spec.2.choose_spec.2.2
  exact ne_of_mem dc (dx.trans cx.symm)

def B1534 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,1,false⟩,⟨2,0,false⟩,⟨2,4,true⟩] []]]]]
def E1534 : Example := ⟨.falseOnOrdinals,B1534⟩

theorem proof1534 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1534 := by
  change ∀ n : Nat, ¬B1534.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1534,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ d ∧ b = x)))))
  rintro ⟨a,h⟩
  obtain ⟨⟨b,ba⟩,f⟩ := within_set h
  obtain ⟨c,ca,d,dc,bd,bx⟩ := f b ba
  have cx := (f c ca).choose_spec.2.choose_spec.2.2
  exact path_ne (.tail (.single bd) dc) (bx.trans cx.symm)

def B1541 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,1,false⟩,⟨2,4,false⟩,⟨4,0,false⟩] []]]]]
def E1541 : Example := ⟨.falseOnOrdinals,B1541⟩

theorem proof1541 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1541 := by
  change ∀ n : Nat, ¬B1541.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1541,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ c ∧ b ∈ᵥ x ∧ x ∈ᵥ d)))))
  rintro ⟨a,h⟩
  obtain ⟨⟨b,ba⟩,f⟩ := within_set h
  obtain ⟨c,ca,d,dc,_,xd⟩ := f b ba
  have cx := (f c ca).choose_spec.2.choose_spec.2.1
  exact no_three dc cx xd

def B1548 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩,⟨4,1,false⟩] []]]]]
def E1548 : Example := ⟨.falseOnOrdinals,B1548⟩

theorem proof1548 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1548 := by
  change ∀ n : Nat, ¬B1548.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1548,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ b ∧ d ∈ᵥ a ∧ x ∈ᵥ c)))))
  rintro ⟨a,h⟩
  obtain ⟨⟨b,ba⟩,f⟩ := within_set h
  obtain ⟨z,za,v⟩ := min_disjoint ba
  obtain ⟨_,_,_,dz,da,_⟩ := f z za
  exact v _ dz da

def B1552 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨4,0,false⟩] []]]]]
def E1552 : Example := ⟨.falseOnOrdinals,B1552⟩

theorem proof1552 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1552 := by
  change ∀ n : Nat, ¬B1552.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1552,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ b ∧ c ∈ᵥ d ∧ x ∈ᵥ d)))))
  rintro ⟨a,h⟩
  obtain ⟨e,f⟩ := within_set h
  obtain ⟨b,ba,v⟩ := bottom (ne_iff_mem.mpr e)
  obtain ⟨c,ca,d,db,cd,_⟩ := f b ba
  exact v c (.tail (.single cd) db) ca

def B1553 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨4,1,false⟩] []]]]]
def E1553 : Example := ⟨.falseOnOrdinals,B1553⟩

theorem proof1553 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1553 := by
  change ∀ n : Nat, ¬B1553.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1553,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ b ∧ c ∈ᵥ d ∧ x ∈ᵥ c)))))
  rintro ⟨a,h⟩
  obtain ⟨e,f⟩ := within_set h
  obtain ⟨b,ba,v⟩ := bottom (ne_iff_mem.mpr e)
  obtain ⟨c,ca,d,db,cd,_⟩ := f b ba
  exact v c (.tail (.single cd) db) ca

def B1554 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨4,2,false⟩] []]]]]
def E1554 : Example := ⟨.falseOnOrdinals,B1554⟩

theorem proof1554 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1554 := by
  change ∀ n : Nat, ¬B1554.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1554,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ b ∧ c ∈ᵥ d ∧ x ∈ᵥ b)))))
  rintro ⟨a,h⟩
  obtain ⟨e,f⟩ := within_set h
  obtain ⟨b,ba,v⟩ := bottom (ne_iff_mem.mpr e)
  obtain ⟨c,ca,d,db,cd,_⟩ := f b ba
  exact v c (.tail (.single cd) db) ca

def B1555 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨4,3,false⟩] []]]]]
def E1555 : Example := ⟨.falseOnOrdinals,B1555⟩

theorem proof1555 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1555 := by
  change ∀ n : Nat, ¬B1555.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1555,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ b ∧ c ∈ᵥ d ∧ x ∈ᵥ a)))))
  rintro ⟨a,h⟩
  obtain ⟨e,f⟩ := within_set h
  obtain ⟨b,ba,v⟩ := bottom (ne_iff_mem.mpr e)
  obtain ⟨c,ca,d,db,cd,_⟩ := f b ba
  exact v c (.tail (.single cd) db) ca

def B1562 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,4,false⟩,⟨4,0,false⟩] []]]]]
def E1562 : Example := ⟨.falseOnOrdinals,B1562⟩

theorem proof1562 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1562 := by
  change ∀ n : Nat, ¬B1562.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1562,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ b ∧ c ∈ᵥ x ∧ x ∈ᵥ d)))))
  rintro ⟨a,h⟩
  obtain ⟨⟨b,ba⟩,f⟩ := within_set h
  obtain ⟨c,ca,_,_,cx,_⟩ := f b ba
  obtain ⟨_,_,d,dc,_,xd⟩ := f c ca
  exact no_three dc cx xd

def B1575 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩,⟨2,4,true⟩] []]]]]
def E1575 : Example := ⟨.falseOnOrdinals,B1575⟩

theorem proof1575 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1575 := by
  change ∀ n : Nat, ¬B1575.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1575,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ a ∧ c ∈ᵥ d ∧ b = x)))))
  rintro ⟨a,h⟩
  obtain ⟨⟨b,ba⟩,f⟩ := within_set h
  obtain ⟨c,ca,d,da,cd,_⟩ := f b ba
  have cx := (f c ca).choose_spec.2.choose_spec.2.2
  have dx := (f d da).choose_spec.2.choose_spec.2.2
  exact ne_of_mem cd (cx.trans dx.symm)

def B1980 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,3,false⟩] [.mk 0 [⟨2,3,false⟩] [.mk 0 [⟨1,4,true⟩,⟨2,0,false⟩,⟨2,1,false⟩] []]]]]
def E1980 : Example := ⟨.falseOnOrdinals,B1980⟩

theorem proof1980 {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] : Example.Valid S E1980 := by
  change ∀ n : Nat, ¬B1980.holds (num (n+3) : S)
  intro n
  let x : S := num (n+3)
  rw [←Block.form_holds]
  simp only [B1980,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    Form.bigAnd,Form.many]
  change ¬(∃ a, ¬(∃ b, ¬(∃ d c, c ∈ᵥ a ∧ ¬(b ∈ᵥ a ∧ ¬(d = x ∧ b ∈ᵥ c ∧ b ∈ᵥ d)))))
  rintro ⟨a,h⟩
  by_cases hz : a = zero
  · subst a
    exact h ⟨zero,fun ⟨_,_,e,_⟩ => empty _ e⟩
  obtain ⟨b,ba,v⟩ := last_or_outside (n+3) hz
  refine h ⟨b,?_⟩
  rintro ⟨d,c,ca,m⟩
  apply m
  refine ⟨ba,?_⟩
  rintro ⟨e,bc,bd⟩
  subst d
  exact v c ca bc bd

def refsE : List Example := [E1092,E1343,E1372,E1373,E1374,E1375,E1377,E1378,E1525,E1534,E1541,E1548,E1552,E1553,E1554,E1555,E1562,E1575,E1980]
theorem refsE_checked {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] :
    ∀ e ∈ refsE, Example.Valid S e := by
  unfold refsE
  refine List.forall_mem_cons.mpr ⟨proof1092,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1343,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1372,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1373,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1374,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1375,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1377,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1378,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1525,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1534,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1541,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1548,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1552,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1553,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1554,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1555,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1562,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1575,?_⟩
  refine List.forall_mem_cons.mpr ⟨proof1980,?_⟩
  simp

end Rayo.BoundaryProofs
