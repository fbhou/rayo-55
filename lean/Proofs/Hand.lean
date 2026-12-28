import Rayo.Checker.Lookup
open Rayo55 Rayo55.Frame Rayo
namespace Rayo.Proofs
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

theorem equiv {P Q : S → Prop} (h : Avoids P) (e : ∀ x, P x ↔ Q x) : Avoids Q :=
  (congrArg Avoids (funext fun _ => propext (e _))).mp h

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

-- Case 11923
def m11923 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨3,4,true⟩] []]]]
theorem avoid11923 : Avoids (S := S) m11923.holds := by
  rw [← Block.form_holds]
  simp only [m11923,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(v2 ∈ᵥ v1) ∧ ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v2 ∧ ¬(v1 = x))))
  apply equiv (Rayo55.M1 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v4,h2⟩
      refine ⟨v3,v4,?_⟩
      refine ⟨h2.2.1,h2.1,?_⟩
      refine mt ?_ h2.2.2
      intro h3
      exact h3.symm
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v4,v3,h2⟩
      refine ⟨v4,v3,?_⟩
      refine ⟨h2.2.1,h2.1,?_⟩
      refine mt ?_ h2.2.2
      intro h3
      exact h3.symm

-- Case 11924
def m11924 : Block := .mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,2,false⟩,⟨1,0,false⟩] [.mk 0 [⟨3,4,true⟩] []]]]
theorem avoid11924 : Avoids (S := S) m11924.holds := by
  rw [← Block.form_holds]
  simp only [m11924,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(v2 ∈ᵥ v1) ∧ ¬(∃ v4 v3, v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v3 ∧ ¬(v1 = x))))
  apply equiv (Rayo55.M1 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v4,h2⟩
      refine ⟨v4,v3,?_⟩
      refine ⟨h2.1,h2.2.1,?_⟩
      refine mt ?_ h2.2.2
      intro h3
      exact h3.symm
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v4,v3,h2⟩
      refine ⟨v3,v4,?_⟩
      refine ⟨h2.1,h2.2.1,?_⟩
      refine mt ?_ h2.2.2
      intro h3
      exact h3.symm

-- Case 11925
def m11925 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [] [.mk 1 [⟨0,3,false⟩] [.mk 1 [⟨0,2,false⟩,⟨2,3,false⟩] []]]]]
theorem avoid11925 : Avoids (S := S) m11925.holds := by
  rw [← Block.form_holds]
  simp only [m11925,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v2, ¬(∃ v3, v3 ∈ᵥ x ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v2 ∈ᵥ v1)))))
  apply equiv (Rayo55.M92 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v2,h2⟩
      refine ⟨v2,?_⟩
      refine mt ?_ h2
      rintro ⟨v3,h3⟩
      refine ⟨v3,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v2,h2⟩
      refine ⟨v2,?_⟩
      refine mt ?_ h2
      rintro ⟨v3,h3⟩
      refine ⟨v3,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11926
def m11926 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [] [.mk 1 [⟨0,3,false⟩] [.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] []]]]]
theorem avoid11926 : Avoids (S := S) m11926.holds := by
  rw [← Block.form_holds]
  simp only [m11926,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v2, ¬(∃ v3, v3 ∈ᵥ x ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v2 ∈ᵥ v4)))))
  apply equiv (Rayo55.M93 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v2,h2⟩
      refine ⟨v2,?_⟩
      refine mt ?_ h2
      rintro ⟨v3,h3⟩
      refine ⟨v3,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v2,h2⟩
      refine ⟨v2,?_⟩
      refine mt ?_ h2
      rintro ⟨v3,h3⟩
      refine ⟨v3,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11927
def m11927 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 1 [⟨0,2,false⟩] []]]]]
theorem avoid11927 : Avoids (S := S) m11927.holds := by
  rw [← Block.form_holds]
  simp only [m11927,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ x ∧ ¬(∃ v4, v4 ∈ᵥ v2)))))
  apply equiv (Rayo55.M94 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v2,h2⟩
      refine ⟨v2,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      rintro ⟨v3,h3⟩
      refine ⟨v3,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v2,h2⟩
      refine ⟨v2,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      rintro ⟨v3,h3⟩
      refine ⟨v3,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      exact h4

-- Case 11928
def m11928 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [] [.mk 1 [⟨0,4,false⟩] [.mk 0 [⟨1,2,false⟩,⟨2,3,false⟩] []]]]]
theorem avoid11928 : Avoids (S := S) m11928.holds := by
  rw [← Block.form_holds]
  simp only [m11928,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v3 v2, ¬(∃ v4, v4 ∈ᵥ x ∧ ¬(v2 ∈ᵥ v3 ∧ v3 ∈ᵥ v1)))))
  apply equiv (Rayo55.M95 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v2,v3,h2⟩
      refine ⟨v2,v3,?_⟩
      refine mt ?_ h2
      rintro ⟨v4,h3⟩
      refine ⟨v4,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v2,h2⟩
      refine ⟨v3,v2,?_⟩
      refine mt ?_ h2
      rintro ⟨v4,h3⟩
      refine ⟨v4,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1⟩

-- Case 11929
def m11929 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [] [.mk 1 [⟨0,4,false⟩] [.mk 0 [⟨1,3,false⟩,⟨2,1,false⟩] []]]]]
theorem avoid11929 : Avoids (S := S) m11929.holds := by
  rw [← Block.form_holds]
  simp only [m11929,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v3 v2, ¬(∃ v4, v4 ∈ᵥ x ∧ ¬(v2 ∈ᵥ v1 ∧ v3 ∈ᵥ v2)))))
  apply equiv (Rayo55.M95 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v2,v3,h2⟩
      refine ⟨v3,v2,?_⟩
      refine mt ?_ h2
      rintro ⟨v4,h3⟩
      refine ⟨v4,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1,h4.2⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v2,h2⟩
      refine ⟨v2,v3,?_⟩
      refine mt ?_ h2
      rintro ⟨v4,h3⟩
      refine ⟨v4,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1,h4.2⟩

-- Case 11930
def m11930 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,4,false⟩] [.mk 0 [⟨2,3,false⟩] []]]]]
theorem avoid11930 : Avoids (S := S) m11930.holds := by
  rw [← Block.form_holds]
  simp only [m11930,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v3 v2, v2 ∈ᵥ v3 ∧ ¬(∃ v4, v4 ∈ᵥ x ∧ ¬(v3 ∈ᵥ v1)))))
  apply equiv (Rayo55.M97 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v2,v3,h2⟩
      refine ⟨v2,v3,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      rintro ⟨v4,h3⟩
      refine ⟨v4,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v2,h2⟩
      refine ⟨v3,v2,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      rintro ⟨v4,h3⟩
      refine ⟨v4,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      exact h4

-- Case 11931
def m11931 : Block := .mk 0 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,2,false⟩] [.mk 1 [⟨0,4,false⟩] [.mk 0 [⟨2,1,false⟩] []]]]]
theorem avoid11931 : Avoids (S := S) m11931.holds := by
  rw [← Block.form_holds]
  simp only [m11931,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v3 v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ x ∧ ¬(v3 ∈ᵥ v2)))))
  apply equiv (Rayo55.M96 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v2,v3,h2⟩
      refine ⟨v3,v2,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      rintro ⟨v4,h3⟩
      refine ⟨v4,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v2,h2⟩
      refine ⟨v2,v3,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      rintro ⟨v4,h3⟩
      refine ⟨v4,?_⟩
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      exact h4

-- Case 11932
def m11932 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 0 [⟨3,4,true⟩] []]]]]
theorem avoid11932 : Avoids (S := S) m11932.holds := by
  rw [← Block.form_holds]
  simp only [m11932,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v2, ¬(v2 ∈ᵥ v1) ∧ ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v2 ∧ ¬(v1 = x)))))
  apply equiv (Rayo55.M91 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h2.1
      intro h3
      exact h3
    · refine mt ?_ h2.2
      rintro ⟨v4,v3,h3⟩
      refine ⟨v4,v3,?_⟩
      refine ⟨h3.2.1,h3.1,?_⟩
      refine mt ?_ h3.2.2
      intro h4
      exact h4.symm
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h2.1
      intro h3
      exact h3
    · refine mt ?_ h2.2
      rintro ⟨v3,v4,h3⟩
      refine ⟨v3,v4,?_⟩
      refine ⟨h3.2.1,h3.1,?_⟩
      refine mt ?_ h3.2.2
      intro h4
      exact h4.symm

-- Case 11933
def m11933 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,2,false⟩,⟨1,0,false⟩] [.mk 0 [⟨3,4,true⟩] []]]]]
theorem avoid11933 : Avoids (S := S) m11933.holds := by
  rw [← Block.form_holds]
  simp only [m11933,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v2, ¬(v2 ∈ᵥ v1) ∧ ¬(∃ v4 v3, v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v3 ∧ ¬(v1 = x)))))
  apply equiv (Rayo55.M91 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h2.1
      intro h3
      exact h3
    · refine mt ?_ h2.2
      rintro ⟨v4,v3,h3⟩
      refine ⟨v3,v4,?_⟩
      refine ⟨h3.1,h3.2.1,?_⟩
      refine mt ?_ h3.2.2
      intro h4
      exact h4.symm
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h2.1
      intro h3
      exact h3
    · refine mt ?_ h2.2
      rintro ⟨v3,v4,h3⟩
      refine ⟨v4,v3,?_⟩
      refine ⟨h3.1,h3.2.1,?_⟩
      refine mt ?_ h3.2.2
      intro h4
      exact h4.symm

-- Case 11934
def m11934 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨2,3,false⟩] []]]]]
theorem avoid11934 : Avoids (S := S) m11934.holds := by
  rw [← Block.form_holds]
  simp only [m11934,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v2, ¬(∃ v3, v3 ∈ᵥ x ∧ ¬(v1 ∈ᵥ x) ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v2 ∈ᵥ v1)))))
  apply equiv (Rayo55.M4 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h2
    rintro ⟨v3,h3⟩
    refine ⟨v3,?_⟩
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h2
    rintro ⟨v3,h3⟩
    refine ⟨v3,?_⟩
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11935
def m11935 : Block := .mk 0 [] [.mk 1 [] [.mk 1 [] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] []]]]]
theorem avoid11935 : Avoids (S := S) m11935.holds := by
  rw [← Block.form_holds]
  simp only [m11935,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v2, ¬(∃ v3, v3 ∈ᵥ x ∧ ¬(v1 ∈ᵥ x) ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v2 ∈ᵥ v4)))))
  apply equiv (Rayo55.M5 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h2
    rintro ⟨v3,h3⟩
    refine ⟨v3,?_⟩
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h2
    rintro ⟨v3,h3⟩
    refine ⟨v3,?_⟩
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11936
def m11936 : Block := .mk 0 [] [.mk 1 [] [.mk 2 [] [.mk 0 [] [.mk 0 [⟨0,3,true⟩,⟨2,0,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨2,3,false⟩] []]]]]
theorem avoid11936 : Avoids (S := S) m11936.holds := by
  rw [← Block.form_holds]
  simp only [m11936,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v3 v2, ¬(¬(v2 = x ∧ v1 ∈ᵥ v2) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v1)))))
  apply equiv (Rayo55.M10 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,h2⟩
    refine ⟨v3,v2,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v2,h2⟩
    refine ⟨v2,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11937
def m11937 : Block := .mk 0 [] [.mk 1 [] [.mk 2 [] [.mk 0 [] [.mk 0 [⟨0,3,true⟩,⟨2,0,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] []]]]]
theorem avoid11937 : Avoids (S := S) m11937.holds := by
  rw [← Block.form_holds]
  simp only [m11937,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v3 v2, ¬(¬(v2 = x ∧ v1 ∈ᵥ v2) ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v4)))))
  apply equiv (Rayo55.M11 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,h2⟩
    refine ⟨v3,v2,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v2,h2⟩
    refine ⟨v2,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11938
def m11938 : Block := .mk 0 [] [.mk 1 [] [.mk 2 [] [.mk 1 [⟨0,4,false⟩] [.mk 0 [⟨3,4,false⟩] [],.mk 0 [⟨1,2,false⟩,⟨2,3,false⟩] []]]]]
theorem avoid11938 : Avoids (S := S) m11938.holds := by
  rw [← Block.form_holds]
  simp only [m11938,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v3 v2, ¬(∃ v4, v4 ∈ᵥ x ∧ ¬(v1 ∈ᵥ x) ∧ ¬(v2 ∈ᵥ v3 ∧ v3 ∈ᵥ v1)))))
  apply equiv (Rayo55.M15 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,h2⟩
    refine ⟨v2,v3,?_⟩
    refine mt ?_ h2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v2,h2⟩
    refine ⟨v3,v2,?_⟩
    refine mt ?_ h2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      intro h4
      refine ⟨h4.2,h4.1⟩

-- Case 11939
def m11939 : Block := .mk 0 [] [.mk 1 [] [.mk 2 [] [.mk 1 [⟨0,4,false⟩] [.mk 0 [⟨3,4,false⟩] [],.mk 0 [⟨1,3,false⟩,⟨2,1,false⟩] []]]]]
theorem avoid11939 : Avoids (S := S) m11939.holds := by
  rw [← Block.form_holds]
  simp only [m11939,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v3 v2, ¬(∃ v4, v4 ∈ᵥ x ∧ ¬(v1 ∈ᵥ x) ∧ ¬(v2 ∈ᵥ v1 ∧ v3 ∈ᵥ v2)))))
  apply equiv (Rayo55.M15 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,h2⟩
    refine ⟨v3,v2,?_⟩
    refine mt ?_ h2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v2,h2⟩
    refine ⟨v2,v3,?_⟩
    refine mt ?_ h2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      intro h4
      refine ⟨h4.1,h4.2⟩

-- Case 11940
def m11940 : Block := .mk 0 [] [.mk 1 [] [.mk 2 [⟨2,0,false⟩] [.mk 0 [] [.mk 0 [⟨0,3,true⟩] [],.mk 1 [⟨0,2,false⟩,⟨2,3,false⟩] []]]]]
theorem avoid11940 : Avoids (S := S) m11940.holds := by
  rw [← Block.form_holds]
  simp only [m11940,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v3 v2, v1 ∈ᵥ v2 ∧ ¬(¬(v2 = x) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v1)))))
  apply equiv (Rayo55.M12 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,h2⟩
    refine ⟨v3,v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4.symm
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v2,h2⟩
    refine ⟨v2,v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4.symm
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11941
def m11941 : Block := .mk 0 [] [.mk 1 [] [.mk 2 [⟨2,0,false⟩] [.mk 0 [] [.mk 0 [⟨0,3,true⟩] [],.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] []]]]]
theorem avoid11941 : Avoids (S := S) m11941.holds := by
  rw [← Block.form_holds]
  simp only [m11941,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v3 v2, v1 ∈ᵥ v2 ∧ ¬(¬(v2 = x) ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v4)))))
  apply equiv (Rayo55.M13 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,h2⟩
    refine ⟨v3,v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4.symm
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v2,h2⟩
    refine ⟨v2,v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4.symm
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11942
def m11942 : Block := .mk 0 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,4,false⟩] [.mk 0 [⟨2,3,false⟩] [],.mk 0 [⟨3,4,false⟩] []]]]]
theorem avoid11942 : Avoids (S := S) m11942.holds := by
  rw [← Block.form_holds]
  simp only [m11942,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v3 v2, v2 ∈ᵥ v3 ∧ ¬(∃ v4, v4 ∈ᵥ x ∧ ¬(v3 ∈ᵥ v1) ∧ ¬(v1 ∈ᵥ x)))))
  apply equiv (Rayo55.M17 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,h2⟩
    refine ⟨v2,v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v2,h2⟩
    refine ⟨v3,v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
    · refine mt ?_ h3.2.2
      intro h4
      exact h4

-- Case 11943
def m11943 : Block := .mk 0 [] [.mk 1 [] [.mk 3 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩,⟨1,3,false⟩] [],.mk 0 [⟨2,4,true⟩,⟨3,2,false⟩] []]]]]
theorem avoid11943 : Avoids (S := S) m11943.holds := by
  rw [← Block.form_holds]
  simp only [m11943,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v4 v3 v2, ¬(¬(v2 ∈ᵥ v3 ∧ v3 ∈ᵥ v1) ∧ ¬(v4 = x ∧ v1 ∈ᵥ v4)))))
  apply equiv (Rayo55.M19 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,v4,h2⟩
    refine ⟨v2,v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,v2,h2⟩
    refine ⟨v4,v3,v2,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1.symm,h4.2⟩

-- Case 11944
def m11944 : Block := .mk 0 [] [.mk 1 [] [.mk 3 [] [.mk 0 [] [.mk 0 [⟨0,3,false⟩,⟨1,0,false⟩] [],.mk 0 [⟨2,4,true⟩,⟨3,2,false⟩] []]]]]
theorem avoid11944 : Avoids (S := S) m11944.holds := by
  rw [← Block.form_holds]
  simp only [m11944,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v4 v3 v2, ¬(¬(v2 ∈ᵥ v1 ∧ v3 ∈ᵥ v2) ∧ ¬(v4 = x ∧ v1 ∈ᵥ v4)))))
  apply equiv (Rayo55.M19 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,v4,h2⟩
    refine ⟨v2,v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,v2,h2⟩
    refine ⟨v4,v2,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1.symm,h4.2⟩

-- Case 11945
def m11945 : Block := .mk 0 [] [.mk 1 [] [.mk 3 [] [.mk 0 [] [.mk 0 [⟨0,4,true⟩,⟨3,0,false⟩] [],.mk 0 [⟨1,2,false⟩,⟨2,3,false⟩] []]]]]
theorem avoid11945 : Avoids (S := S) m11945.holds := by
  rw [← Block.form_holds]
  simp only [m11945,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v4 v3 v2, ¬(¬(v2 = x ∧ v1 ∈ᵥ v2) ∧ ¬(v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v1)))))
  apply equiv (Rayo55.M19 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,v4,h2⟩
    refine ⟨v3,v4,v2,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,v2,h2⟩
    refine ⟨v2,v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2,h4.1⟩

-- Case 11946
def m11946 : Block := .mk 0 [] [.mk 1 [] [.mk 3 [] [.mk 0 [] [.mk 0 [⟨0,4,true⟩,⟨3,0,false⟩] [],.mk 0 [⟨1,3,false⟩,⟨2,1,false⟩] []]]]]
theorem avoid11946 : Avoids (S := S) m11946.holds := by
  rw [← Block.form_holds]
  simp only [m11946,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v4 v3 v2, ¬(¬(v2 = x ∧ v1 ∈ᵥ v2) ∧ ¬(v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v3)))))
  apply equiv (Rayo55.M19 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,v4,h2⟩
    refine ⟨v4,v3,v2,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,v2,h2⟩
    refine ⟨v2,v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1,h4.2⟩

-- Case 11947
def m11947 : Block := .mk 0 [] [.mk 1 [] [.mk 3 [⟨0,1,false⟩] [.mk 0 [] [.mk 0 [⟨1,3,false⟩] [],.mk 0 [⟨2,4,true⟩,⟨3,2,false⟩] []]]]]
theorem avoid11947 : Avoids (S := S) m11947.holds := by
  rw [← Block.form_holds]
  simp only [m11947,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v4 v3 v2, v2 ∈ᵥ v3 ∧ ¬(¬(v3 ∈ᵥ v1) ∧ ¬(v4 = x ∧ v1 ∈ᵥ v4)))))
  apply equiv (Rayo55.M23 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,v4,h2⟩
    refine ⟨v3,v2,v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1.symm,h4.2⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,v2,h2⟩
    refine ⟨v3,v4,v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1.symm,h4.2⟩

-- Case 11948
def m11948 : Block := .mk 0 [] [.mk 1 [] [.mk 3 [⟨3,0,false⟩] [.mk 0 [] [.mk 0 [⟨0,4,true⟩] [],.mk 0 [⟨1,2,false⟩,⟨2,3,false⟩] []]]]]
theorem avoid11948 : Avoids (S := S) m11948.holds := by
  rw [← Block.form_holds]
  simp only [m11948,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v4 v3 v2, v1 ∈ᵥ v2 ∧ ¬(¬(v2 = x) ∧ ¬(v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v1)))))
  apply equiv (Rayo55.M22 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,v4,h2⟩
    refine ⟨v3,v4,v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4.symm
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,v2,h2⟩
    refine ⟨v2,v4,v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4.symm
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2,h4.1⟩

-- Case 11949
def m11949 : Block := .mk 0 [] [.mk 1 [] [.mk 3 [⟨3,0,false⟩] [.mk 0 [] [.mk 0 [⟨0,4,true⟩] [],.mk 0 [⟨1,3,false⟩,⟨2,1,false⟩] []]]]]
theorem avoid11949 : Avoids (S := S) m11949.holds := by
  rw [← Block.form_holds]
  simp only [m11949,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v4 v3 v2, v1 ∈ᵥ v2 ∧ ¬(¬(v2 = x) ∧ ¬(v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v3)))))
  apply equiv (Rayo55.M22 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,v4,h2⟩
    refine ⟨v4,v3,v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4.symm
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,v2,h2⟩
    refine ⟨v2,v3,v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4.symm
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1,h4.2⟩

-- Case 11950
def m11950 : Block := .mk 0 [] [.mk 1 [] [.mk 3 [⟨0,1,false⟩,⟨3,2,false⟩] [.mk 0 [] [.mk 0 [⟨1,3,false⟩] [],.mk 0 [⟨2,4,true⟩] []]]]]
theorem avoid11950 : Avoids (S := S) m11950.holds := by
  rw [← Block.form_holds]
  simp only [m11950,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, ¬(∃ v4 v3 v2, v2 ∈ᵥ v3 ∧ v1 ∈ᵥ v4 ∧ ¬(¬(v3 ∈ᵥ v1) ∧ ¬(v4 = x)))))
  apply equiv (Rayo55.M25 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v2,v3,v4,h2⟩
    refine ⟨v3,v2,v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4.symm
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,v2,h2⟩
    refine ⟨v3,v4,v2,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      intro h4
      exact h4.symm

-- Case 11951
def m11951 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [] [.mk 0 [⟨2,3,true⟩] [.mk 1 [⟨0,1,false⟩,⟨1,2,false⟩] []]]]]
theorem avoid11951 : Avoids (S := S) m11951.holds := by
  rw [← Block.form_holds]
  simp only [m11951,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ v2) ∧ ¬(∃ v3, ¬(v2 = x ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v1)))))
  apply equiv (Rayo55.M100 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,h2⟩
      refine ⟨v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1.symm,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,h2⟩
      refine ⟨v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1.symm,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11952
def m11952 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,1,false⟩] [],.mk 1 [] [.mk 0 [⟨2,3,true⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11952 : Avoids (S := S) m11952.holds := by
  rw [← Block.form_holds]
  simp only [m11952,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ v2) ∧ ¬(∃ v3, ¬(v2 = x ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v4)))))
  apply equiv (Rayo55.M101 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,h2⟩
      refine ⟨v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1.symm,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,h2⟩
      refine ⟨v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1.symm,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11953
def m11953 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,2,false⟩] [],.mk 1 [] [.mk 0 [⟨2,3,false⟩] [.mk 1 [⟨0,1,false⟩,⟨1,2,false⟩] []]]]]
theorem avoid11953 : Avoids (S := S) m11953.holds := by
  rw [← Block.form_holds]
  simp only [m11953,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v3, ¬(v2 ∈ᵥ x ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v1)))))
  apply equiv (Rayo55.M98 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,h2⟩
      refine ⟨v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,h2⟩
      refine ⟨v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11954
def m11954 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,2,false⟩] [],.mk 1 [] [.mk 0 [⟨2,3,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11954 : Avoids (S := S) m11954.holds := by
  rw [← Block.form_holds]
  simp only [m11954,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v3, ¬(v2 ∈ᵥ x ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v4)))))
  apply equiv (Rayo55.M99 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,h2⟩
      refine ⟨v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,h2⟩
      refine ⟨v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11955
def m11955 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,2,false⟩] [],.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨2,3,false⟩] [.mk 1 [⟨0,1,false⟩] []]]]]
theorem avoid11955 : Avoids (S := S) m11955.holds := by
  rw [← Block.form_holds]
  simp only [m11955,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(v2 ∈ᵥ x ∧ ¬(∃ v4, v4 ∈ᵥ v3)))))
  apply equiv (Rayo55.M102 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,h2⟩
      refine ⟨v3,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,h2⟩
      refine ⟨v3,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      exact h4

-- Case 11956
def m11956 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [] [.mk 0 [⟨3,4,true⟩] [.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩] []]]]]
theorem avoid11956 : Avoids (S := S) m11956.holds := by
  rw [← Block.form_holds]
  simp only [m11956,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ v2) ∧ ¬(∃ v4 v3, ¬(v2 = x ∧ ¬(v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v1)))))
  apply equiv (Rayo55.M104 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v4,h2⟩
      refine ⟨v3,v4,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1.symm,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v4,v3,h2⟩
      refine ⟨v4,v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1.symm,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1⟩

-- Case 11957
def m11957 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [] [.mk 0 [⟨3,4,true⟩] [.mk 0 [⟨0,2,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11957 : Avoids (S := S) m11957.holds := by
  rw [← Block.form_holds]
  simp only [m11957,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ v2) ∧ ¬(∃ v4 v3, ¬(v2 = x ∧ ¬(v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v3)))))
  apply equiv (Rayo55.M104 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v4,h2⟩
      refine ⟨v4,v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1.symm,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1,h4.2⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v4,v3,h2⟩
      refine ⟨v3,v4,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1.symm,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1,h4.2⟩

-- Case 11958
def m11958 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,2,false⟩] [],.mk 2 [] [.mk 0 [⟨3,4,false⟩] [.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩] []]]]]
theorem avoid11958 : Avoids (S := S) m11958.holds := by
  rw [← Block.form_holds]
  simp only [m11958,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v4 v3, ¬(v2 ∈ᵥ x ∧ ¬(v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v1)))))
  apply equiv (Rayo55.M103 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v4,h2⟩
      refine ⟨v3,v4,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v4,v3,h2⟩
      refine ⟨v4,v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1⟩

-- Case 11959
def m11959 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,2,false⟩] [],.mk 2 [] [.mk 0 [⟨3,4,false⟩] [.mk 0 [⟨0,2,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11959 : Avoids (S := S) m11959.holds := by
  rw [← Block.form_holds]
  simp only [m11959,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v4 v3, ¬(v2 ∈ᵥ x ∧ ¬(v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v3)))))
  apply equiv (Rayo55.M103 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v4,h2⟩
      refine ⟨v4,v3,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1,h4.2⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v4,v3,h2⟩
      refine ⟨v3,v4,?_⟩
      refine mt ?_ h2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1,h4.2⟩

-- Case 11960
def m11960 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,1,false⟩] [],.mk 2 [⟨0,1,false⟩] [.mk 0 [⟨3,4,true⟩] [.mk 0 [⟨1,2,false⟩] []]]]]
theorem avoid11960 : Avoids (S := S) m11960.holds := by
  rw [← Block.form_holds]
  simp only [m11960,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ v2) ∧ ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ ¬(v2 = x ∧ ¬(v4 ∈ᵥ v1)))))
  apply equiv (Rayo55.M106 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v4,h2⟩
      refine ⟨v3,v4,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      intro h3
      refine ⟨h3.1.symm,?_⟩
      refine mt ?_ h3.2
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v4,v3,h2⟩
      refine ⟨v4,v3,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      intro h3
      refine ⟨h3.1.symm,?_⟩
      refine mt ?_ h3.2
      intro h4
      exact h4

-- Case 11961
def m11961 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,2,false⟩] [],.mk 2 [⟨0,1,false⟩] [.mk 0 [⟨3,4,false⟩] [.mk 0 [⟨1,2,false⟩] []]]]]
theorem avoid11961 : Avoids (S := S) m11961.holds := by
  rw [← Block.form_holds]
  simp only [m11961,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ ¬(v2 ∈ᵥ x ∧ ¬(v4 ∈ᵥ v1)))))
  apply equiv (Rayo55.M105 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v4,h2⟩
      refine ⟨v3,v4,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v4,v3,h2⟩
      refine ⟨v4,v3,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      exact h4

-- Case 11962
def m11962 : Block := .mk 0 [] [.mk 2 [] [.mk 0 [⟨0,2,false⟩] [],.mk 2 [⟨0,2,false⟩] [.mk 0 [⟨3,4,false⟩] [.mk 0 [⟨1,0,false⟩] []]]]]
theorem avoid11962 : Avoids (S := S) m11962.holds := by
  rw [← Block.form_holds]
  simp only [m11962,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(v1 ∈ᵥ x) ∧ ¬(∃ v4 v3, v3 ∈ᵥ v1 ∧ ¬(v2 ∈ᵥ x ∧ ¬(v4 ∈ᵥ v3)))))
  apply equiv (Rayo55.M107 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v3,v4,h2⟩
      refine ⟨v4,v3,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.1
      intro h2
      exact h2
    · refine mt ?_ h1.2
      rintro ⟨v4,v3,h2⟩
      refine ⟨v3,v4,?_⟩
      refine ⟨h2.1,?_⟩
      refine mt ?_ h2.2
      intro h3
      refine ⟨h3.1,?_⟩
      refine mt ?_ h3.2
      intro h4
      exact h4

-- Case 11963
def m11963 : Block := .mk 0 [] [.mk 2 [] [.mk 1 [] [.mk 0 [⟨1,3,false⟩] [.mk 0 [⟨2,3,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨1,3,false⟩] []]]]]
theorem avoid11963 : Avoids (S := S) m11963.holds := by
  rw [← Block.form_holds]
  simp only [m11963,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(∃ v3, ¬(v1 ∈ᵥ x ∧ ¬(v2 ∈ᵥ x) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v2)))))
  apply equiv (Rayo55.M34 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11964
def m11964 : Block := .mk 0 [] [.mk 2 [] [.mk 1 [] [.mk 0 [⟨1,3,false⟩] [.mk 0 [⟨2,3,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11964 : Avoids (S := S) m11964.holds := by
  rw [← Block.form_holds]
  simp only [m11964,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(∃ v3, ¬(v1 ∈ᵥ x ∧ ¬(v2 ∈ᵥ x) ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4)))))
  apply equiv (Rayo55.M35 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11965
def m11965 : Block := .mk 0 [] [.mk 2 [] [.mk 1 [] [.mk 0 [⟨1,3,true⟩] [.mk 0 [⟨2,1,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨1,3,false⟩] []]]]]
theorem avoid11965 : Avoids (S := S) m11965.holds := by
  rw [← Block.form_holds]
  simp only [m11965,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(∃ v3, ¬(v1 = x ∧ ¬(v2 ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v2)))))
  apply equiv (Rayo55.M32 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1.symm,?_,?_⟩
    · refine mt ?_ h3.2.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1.symm,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11966
def m11966 : Block := .mk 0 [] [.mk 2 [] [.mk 1 [] [.mk 0 [⟨1,3,true⟩] [.mk 0 [⟨2,1,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11966 : Avoids (S := S) m11966.holds := by
  rw [← Block.form_holds]
  simp only [m11966,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(∃ v3, ¬(v1 = x ∧ ¬(v2 ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4)))))
  apply equiv (Rayo55.M33 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1.symm,?_,?_⟩
    · refine mt ?_ h3.2.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1.symm,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11967
def m11967 : Block := .mk 0 [] [.mk 2 [] [.mk 2 [] [.mk 0 [⟨2,4,false⟩] [.mk 0 [⟨3,4,false⟩] [],.mk 0 [⟨0,1,false⟩,⟨1,3,false⟩] []]]]]
theorem avoid11967 : Avoids (S := S) m11967.holds := by
  rw [← Block.form_holds]
  simp only [m11967,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(∃ v4 v3, ¬(v1 ∈ᵥ x ∧ ¬(v2 ∈ᵥ x) ∧ ¬(v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v2)))))
  apply equiv (Rayo55.M41 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      intro h4
      refine ⟨h4.2,h4.1⟩

-- Case 11968
def m11968 : Block := .mk 0 [] [.mk 2 [] [.mk 2 [] [.mk 0 [⟨2,4,false⟩] [.mk 0 [⟨3,4,false⟩] [],.mk 0 [⟨0,3,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11968 : Avoids (S := S) m11968.holds := by
  rw [← Block.form_holds]
  simp only [m11968,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(∃ v4 v3, ¬(v1 ∈ᵥ x ∧ ¬(v2 ∈ᵥ x) ∧ ¬(v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v3)))))
  apply equiv (Rayo55.M41 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      intro h4
      refine ⟨h4.1,h4.2⟩

-- Case 11969
def m11969 : Block := .mk 0 [] [.mk 2 [] [.mk 2 [] [.mk 0 [⟨2,4,true⟩] [.mk 0 [⟨3,2,false⟩] [],.mk 0 [⟨0,1,false⟩,⟨1,3,false⟩] []]]]]
theorem avoid11969 : Avoids (S := S) m11969.holds := by
  rw [← Block.form_holds]
  simp only [m11969,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(∃ v4 v3, ¬(v1 = x ∧ ¬(v2 ∈ᵥ v1) ∧ ¬(v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v2)))))
  apply equiv (Rayo55.M40 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1.symm,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1.symm,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      intro h4
      refine ⟨h4.2,h4.1⟩

-- Case 11970
def m11970 : Block := .mk 0 [] [.mk 2 [] [.mk 2 [] [.mk 0 [⟨2,4,true⟩] [.mk 0 [⟨3,2,false⟩] [],.mk 0 [⟨0,3,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11970 : Avoids (S := S) m11970.holds := by
  rw [← Block.form_holds]
  simp only [m11970,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(∃ v4 v3, ¬(v1 = x ∧ ¬(v2 ∈ᵥ v1) ∧ ¬(v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v3)))))
  apply equiv (Rayo55.M40 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1.symm,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨h3.1.symm,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      intro h4
      refine ⟨h4.1,h4.2⟩

-- Case 11971
def m11971 : Block := .mk 0 [] [.mk 2 [] [.mk 2 [⟨0,1,false⟩] [.mk 0 [⟨2,4,false⟩] [.mk 0 [⟨1,3,false⟩] [],.mk 0 [⟨3,4,false⟩] []]]]]
theorem avoid11971 : Avoids (S := S) m11971.holds := by
  rw [← Block.form_holds]
  simp only [m11971,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ ¬(v1 ∈ᵥ x ∧ ¬(v4 ∈ᵥ v2) ∧ ¬(v2 ∈ᵥ x)))))
  apply equiv (Rayo55.M45 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.1,?_,?_⟩
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
    · refine mt ?_ h3.2.2
      intro h4
      exact h4

-- Case 11972
def m11972 : Block := .mk 0 [] [.mk 2 [] [.mk 2 [⟨0,1,false⟩] [.mk 0 [⟨2,4,true⟩] [.mk 0 [⟨1,3,false⟩] [],.mk 0 [⟨3,2,false⟩] []]]]]
theorem avoid11972 : Avoids (S := S) m11972.holds := by
  rw [← Block.form_holds]
  simp only [m11972,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ ¬(v1 = x ∧ ¬(v4 ∈ᵥ v2) ∧ ¬(v2 ∈ᵥ v1)))))
  apply equiv (Rayo55.M43 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.1.symm,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.1.symm,?_,?_⟩
    · refine mt ?_ h3.2.2
      intro h4
      exact h4
    · refine mt ?_ h3.2.1
      intro h4
      exact h4

-- Case 11973
def m11973 : Block := .mk 0 [] [.mk 2 [⟨0,2,false⟩] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨2,3,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨1,3,false⟩] []]]]]
theorem avoid11973 : Avoids (S := S) m11973.holds := by
  rw [← Block.form_holds]
  simp only [m11973,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ x ∧ ¬(∃ v3, ¬(¬(v2 ∈ᵥ x) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v2)))))
  apply equiv (Rayo55.M36 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11974
def m11974 : Block := .mk 0 [] [.mk 2 [⟨0,2,false⟩] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨2,3,false⟩] [],.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11974 : Avoids (S := S) m11974.holds := by
  rw [← Block.form_holds]
  simp only [m11974,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ x ∧ ¬(∃ v3, ¬(¬(v2 ∈ᵥ x) ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4)))))
  apply equiv (Rayo55.M37 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11975
def m11975 : Block := .mk 0 [] [.mk 2 [⟨0,2,false⟩] [.mk 2 [] [.mk 0 [] [.mk 0 [⟨3,4,false⟩] [],.mk 0 [⟨0,1,false⟩,⟨1,3,false⟩] []]]]]
theorem avoid11975 : Avoids (S := S) m11975.holds := by
  rw [← Block.form_holds]
  simp only [m11975,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ x ∧ ¬(∃ v4 v3, ¬(¬(v2 ∈ᵥ x) ∧ ¬(v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v2)))))
  apply equiv (Rayo55.M47 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2,h4.1⟩

-- Case 11976
def m11976 : Block := .mk 0 [] [.mk 2 [⟨0,2,false⟩] [.mk 2 [] [.mk 0 [] [.mk 0 [⟨3,4,false⟩] [],.mk 0 [⟨0,3,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11976 : Avoids (S := S) m11976.holds := by
  rw [← Block.form_holds]
  simp only [m11976,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ x ∧ ¬(∃ v4 v3, ¬(¬(v2 ∈ᵥ x) ∧ ¬(v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v3)))))
  apply equiv (Rayo55.M47 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1,h4.2⟩

-- Case 11977
def m11977 : Block := .mk 0 [] [.mk 2 [⟨0,2,false⟩] [.mk 2 [⟨0,1,false⟩] [.mk 0 [] [.mk 0 [⟨1,3,false⟩] [],.mk 0 [⟨3,4,false⟩] []]]]]
theorem avoid11977 : Avoids (S := S) m11977.holds := by
  rw [← Block.form_holds]
  simp only [m11977,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ x ∧ ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ ¬(¬(v4 ∈ᵥ v2) ∧ ¬(v2 ∈ᵥ x)))))
  apply equiv (Rayo55.M49 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
    · refine mt ?_ h3.2
      intro h4
      exact h4
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
    · refine mt ?_ h3.2
      intro h4
      exact h4

-- Case 11978
def m11978 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨1,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨1,2,false⟩,⟨3,4,true⟩] []]]]]
theorem avoid11978 : Avoids (S := S) m11978.holds := by
  rw [← Block.form_holds]
  simp only [m11978,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v3, ¬(¬(v2 ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v2 ∧ v1 = x)))))
  apply equiv (Rayo55.M58 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2.2,h4.2.1,h4.1.symm⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2.2.symm,h4.2.1,h4.1⟩

-- Case 11979
def m11979 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨1,2,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨3,4,true⟩] []]]]]
theorem avoid11979 : Avoids (S := S) m11979.holds := by
  rw [← Block.form_holds]
  simp only [m11979,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v3, ¬(¬(v2 ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4 ∧ v1 = x)))))
  apply equiv (Rayo55.M59 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2.2,h4.2.1,h4.1.symm⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2.2.symm,h4.2.1,h4.1⟩

-- Case 11980
def m11980 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨1,2,false⟩,⟨2,3,true⟩] [],.mk 1 [⟨0,1,false⟩,⟨1,2,false⟩] []]]]]
theorem avoid11980 : Avoids (S := S) m11980.holds := by
  rw [← Block.form_holds]
  simp only [m11980,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v3, ¬(¬(v2 ∈ᵥ v1 ∧ v1 = x) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v2)))))
  apply equiv (Rayo55.M56 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2,h4.1.symm⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2.symm,h4.1⟩
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11981
def m11981 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [] [.mk 0 [] [.mk 0 [⟨1,2,false⟩,⟨2,3,true⟩] [],.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11981 : Avoids (S := S) m11981.holds := by
  rw [← Block.form_holds]
  simp only [m11981,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v3, ¬(¬(v2 ∈ᵥ v1 ∧ v1 = x) ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4)))))
  apply equiv (Rayo55.M57 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2,h4.1.symm⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2.symm,h4.1⟩
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11982
def m11982 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨2,3,true⟩] [.mk 0 [] [.mk 0 [⟨1,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨1,2,false⟩] []]]]]
theorem avoid11982 : Avoids (S := S) m11982.holds := by
  rw [← Block.form_holds]
  simp only [m11982,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v3, v1 = x ∧ ¬(¬(v2 ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v2)))))
  apply equiv (Rayo55.M60 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1.symm,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1.symm,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11983
def m11983 : Block := .mk 1 [] [.mk 1 [] [.mk 1 [⟨2,3,true⟩] [.mk 0 [] [.mk 0 [⟨1,2,false⟩] [],.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11983 : Avoids (S := S) m11983.holds := by
  rw [← Block.form_holds]
  simp only [m11983,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v3, v1 = x ∧ ¬(¬(v2 ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4)))))
  apply equiv (Rayo55.M61 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1.symm,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1.symm,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      rintro ⟨v4,h4⟩
      refine ⟨v4,?_⟩
      refine ⟨h4.2,h4.1⟩

-- Case 11984
def m11984 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [] [.mk 0 [] [.mk 0 [⟨2,3,false⟩] [],.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩,⟨3,4,true⟩] []]]]]
theorem avoid11984 : Avoids (S := S) m11984.holds := by
  rw [← Block.form_holds]
  simp only [m11984,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, ¬(¬(v2 ∈ᵥ v1) ∧ ¬(v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v2 ∧ v1 = x)))))
  apply equiv (Rayo55.M65 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2.2,h4.2.1,h4.1.symm⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2.2.symm,h4.2.1,h4.1⟩

-- Case 11985
def m11985 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [] [.mk 0 [] [.mk 0 [⟨2,3,false⟩] [],.mk 0 [⟨0,2,false⟩,⟨1,0,false⟩,⟨3,4,true⟩] []]]]]
theorem avoid11985 : Avoids (S := S) m11985.holds := by
  rw [← Block.form_holds]
  simp only [m11985,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, ¬(¬(v2 ∈ᵥ v1) ∧ ¬(v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v3 ∧ v1 = x)))))
  apply equiv (Rayo55.M65 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2.1,h4.2.2,h4.1.symm⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2.2.symm,h4.1,h4.2.1⟩

-- Case 11986
def m11986 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [] [.mk 0 [] [.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩] [],.mk 0 [⟨2,3,false⟩,⟨3,4,true⟩] []]]]]
theorem avoid11986 : Avoids (S := S) m11986.holds := by
  rw [← Block.form_holds]
  simp only [m11986,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, ¬(¬(v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v2) ∧ ¬(v2 ∈ᵥ v1 ∧ v1 = x)))))
  apply equiv (Rayo55.M64 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1.symm⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2.symm,h4.1⟩

-- Case 11987
def m11987 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [] [.mk 0 [] [.mk 0 [⟨0,2,false⟩,⟨1,0,false⟩] [],.mk 0 [⟨2,3,false⟩,⟨3,4,true⟩] []]]]]
theorem avoid11987 : Avoids (S := S) m11987.holds := by
  rw [← Block.form_holds]
  simp only [m11987,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, ¬(¬(v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v3) ∧ ¬(v2 ∈ᵥ v1 ∧ v1 = x)))))
  apply equiv (Rayo55.M64 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1.symm⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine mt ?_ h2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2.symm,h4.1⟩

-- Case 11988
def m11988 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 0 [] [.mk 0 [⟨1,2,false⟩] [],.mk 0 [⟨2,3,false⟩,⟨3,4,true⟩] []]]]]
theorem avoid11988 : Avoids (S := S) m11988.holds := by
  rw [← Block.form_holds]
  simp only [m11988,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ ¬(¬(v4 ∈ᵥ v2) ∧ ¬(v2 ∈ᵥ v1 ∧ v1 = x)))))
  apply equiv (Rayo55.M70 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1.symm⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2.symm,h4.1⟩

-- Case 11989
def m11989 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩] [.mk 0 [] [.mk 0 [⟨2,3,false⟩] [],.mk 0 [⟨1,2,false⟩,⟨3,4,true⟩] []]]]]
theorem avoid11989 : Avoids (S := S) m11989.holds := by
  rw [← Block.form_holds]
  simp only [m11989,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ ¬(¬(v2 ∈ᵥ v1) ∧ ¬(v4 ∈ᵥ v2 ∧ v1 = x)))))
  apply equiv (Rayo55.M71 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1.symm⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2.symm,h4.1⟩

-- Case 11990
def m11990 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨3,4,true⟩] [.mk 0 [] [.mk 0 [⟨2,3,false⟩] [],.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩] []]]]]
theorem avoid11990 : Avoids (S := S) m11990.holds := by
  rw [← Block.form_holds]
  simp only [m11990,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v1 = x ∧ ¬(¬(v2 ∈ᵥ v1) ∧ ¬(v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v2)))))
  apply equiv (Rayo55.M69 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.1.symm,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.2,h4.1⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.1.symm,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.2,h4.1⟩

-- Case 11991
def m11991 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨3,4,true⟩] [.mk 0 [] [.mk 0 [⟨2,3,false⟩] [],.mk 0 [⟨0,2,false⟩,⟨1,0,false⟩] []]]]]
theorem avoid11991 : Avoids (S := S) m11991.holds := by
  rw [← Block.form_holds]
  simp only [m11991,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v1 = x ∧ ¬(¬(v2 ∈ᵥ v1) ∧ ¬(v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v3)))))
  apply equiv (Rayo55.M69 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.1.symm,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      refine ⟨h4.1,h4.2⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.1.symm,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.2
      intro h4
      exact h4
    · refine mt ?_ h3.1
      intro h4
      refine ⟨h4.1,h4.2⟩

-- Case 11992
def m11992 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨3,4,true⟩] [.mk 0 [] [.mk 0 [⟨1,2,false⟩] [],.mk 0 [⟨2,3,false⟩] []]]]]
theorem avoid11992 : Avoids (S := S) m11992.holds := by
  rw [← Block.form_holds]
  simp only [m11992,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v1 = x ∧ ¬(¬(v4 ∈ᵥ v2) ∧ ¬(v2 ∈ᵥ v1)))))
  apply equiv (Rayo55.M73 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.1,h2.1.symm,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
    · refine mt ?_ h3.2
      intro h4
      exact h4
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.1.symm,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    refine ⟨?_,?_⟩
    · refine mt ?_ h3.1
      intro h4
      exact h4
    · refine mt ?_ h3.2
      intro h4
      exact h4

-- Case 11993
def m11993 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,1,false⟩,⟨0,3,false⟩,⟨1,2,false⟩] []]]
theorem avoid11993 : Avoids (S := S) m11993.holds := by
  rw [← Block.form_holds]
  simp only [m11993,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v2)))
  apply equiv (Rayo55.L3 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 11994
def m11994 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,1,false⟩,⟨1,3,false⟩,⟨2,0,false⟩] []]]
theorem avoid11994 : Avoids (S := S) m11994.holds := by
  rw [← Block.form_holds]
  simp only [m11994,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v1 ∧ v2 ∈ᵥ v3)))
  apply equiv (Rayo55.L2 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 11995
def m11995 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,2,false⟩,⟨1,0,false⟩,⟨1,3,false⟩] []]]
theorem avoid11995 : Avoids (S := S) m11995.holds := by
  rw [← Block.form_holds]
  simp only [m11995,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v3 ∧ v4 ∈ᵥ v1)))
  apply equiv (Rayo55.L3 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.1,h2.2.2,h2.2.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.1,h2.2.2,h2.2.1⟩

-- Case 11996
def m11996 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,2,false⟩,⟨1,3,false⟩,⟨2,1,false⟩] []]]
theorem avoid11996 : Avoids (S := S) m11996.holds := by
  rw [← Block.form_holds]
  simp only [m11996,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v1 ∧ v2 ∈ᵥ v4)))
  apply equiv (Rayo55.L0 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 11997
def m11997 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,3,false⟩,⟨1,0,false⟩,⟨2,1,false⟩] []]]
theorem avoid11997 : Avoids (S := S) m11997.holds := by
  rw [← Block.form_holds]
  simp only [m11997,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v4)))
  apply equiv (Rayo55.L2 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.1,h2.2.2,h2.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2,h2.1,h2.2.1⟩

-- Case 11998
def m11998 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,3,false⟩,⟨1,2,false⟩,⟨2,0,false⟩] []]]
theorem avoid11998 : Avoids (S := S) m11998.holds := by
  rw [← Block.form_holds]
  simp only [m11998,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v2 ∧ v2 ∈ᵥ v3)))
  apply equiv (Rayo55.L0 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.1,h2.2.2,h2.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2,h2.1,h2.2.1⟩

-- Case 11999
def m11999 : Block := .mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,1,false⟩,⟨1,3,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩] []]]
theorem avoid11999 : Avoids (S := S) m11999.holds := by
  rw [← Block.form_holds]
  simp only [m11999,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, v1 ∈ᵥ x ∧ ¬(∃ v3 v2, v2 ∈ᵥ v3 ∧ v3 ∈ᵥ x ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v2 ∈ᵥ v4)))
  apply equiv (Rayo55.L23 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,v2,h1⟩
    refine ⟨v2,v3,?_⟩
    refine ⟨h1.1,h1.2.1,?_⟩
    refine mt ?_ h1.2.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,v3,h1⟩
    refine ⟨v3,v2,?_⟩
    refine ⟨h1.1,h1.2.1,?_⟩
    refine mt ?_ h1.2.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2,h2.1⟩

-- Case 12000
def m12000 : Block := .mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,3,false⟩,⟨1,0,false⟩] [.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩] []]]
theorem avoid12000 : Avoids (S := S) m12000.holds := by
  rw [← Block.form_holds]
  simp only [m12000,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, v1 ∈ᵥ x ∧ ¬(∃ v3 v2, v2 ∈ᵥ x ∧ v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v4)))
  apply equiv (Rayo55.L23 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,v2,h1⟩
    refine ⟨v3,v2,?_⟩
    refine ⟨h1.2.1,h1.1,?_⟩
    refine mt ?_ h1.2.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,v3,h1⟩
    refine ⟨v2,v3,?_⟩
    refine ⟨h1.2.1,h1.1,?_⟩
    refine mt ?_ h1.2.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2,h2.1⟩

-- Case 12001
def m12001 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩,⟨4,1,false⟩] []]]
theorem avoid12001 : Avoids (S := S) m12001.holds := by
  rw [← Block.form_holds]
  simp only [m12001,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v4 ∈ᵥ v2 ∧ x ∈ᵥ v3)))
  apply equiv (Rayo55.L13 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12002
def m12002 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨0,4,false⟩,⟨4,1,false⟩] []]]
theorem avoid12002 : Avoids (S := S) m12002.holds := by
  rw [← Block.form_holds]
  simp only [m12002,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v4 ∈ᵥ x ∧ x ∈ᵥ v3)))
  apply equiv (Rayo55.L12 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12003
def m12003 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩,⟨1,4,true⟩] []]]
theorem avoid12003 : Avoids (S := S) m12003.holds := by
  rw [← Block.form_holds]
  simp only [m12003,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4 ∧ v3 = x)))
  apply equiv (Rayo55.L16 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1.symm⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2.symm,h2.2.1,h2.1⟩

-- Case 12004
def m12004 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩,⟨4,1,false⟩] []]]
theorem avoid12004 : Avoids (S := S) m12004.holds := by
  rw [← Block.form_holds]
  simp only [m12004,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4 ∧ x ∈ᵥ v3)))
  apply equiv (Rayo55.L11 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12005
def m12005 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,4,false⟩,⟨4,0,false⟩] []]]
theorem avoid12005 : Avoids (S := S) m12005.holds := by
  rw [← Block.form_holds]
  simp only [m12005,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ x ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L17 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12006
def m12006 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,4,true⟩,⟨2,0,false⟩] []]]
theorem avoid12006 : Avoids (S := S) m12006.holds := by
  rw [← Block.form_holds]
  simp only [m12006,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 = x ∧ v1 ∈ᵥ v4)))
  apply equiv (Rayo55.L15 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.1.symm,h2.2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1.symm,h2.2.2,h2.1⟩

-- Case 12007
def m12007 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,4,true⟩,⟨4,0,false⟩] []]]
theorem avoid12007 : Avoids (S := S) m12007.holds := by
  rw [← Block.form_holds]
  simp only [m12007,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 = x ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L14 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.1.symm,h2.2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1.symm,h2.2.2,h2.1⟩

-- Case 12008
def m12008 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨2,0,false⟩,⟨4,1,false⟩] []]]
theorem avoid12008 : Avoids (S := S) m12008.holds := by
  rw [← Block.form_holds]
  simp only [m12008,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v1 ∈ᵥ v4 ∧ x ∈ᵥ v3)))
  apply equiv (Rayo55.L10 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12009
def m12009 : Block := .mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] []]]
theorem avoid12009 : Avoids (S := S) m12009.holds := by
  rw [← Block.form_holds]
  simp only [m12009,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v4 ∈ᵥ v2 ∧ v2 ∈ᵥ v3)))
  apply equiv (Rayo55.L6 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12010
def m12010 : Block := .mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨1,3,true⟩] []]]
theorem avoid12010 : Avoids (S := S) m12010.holds := by
  rw [← Block.form_holds]
  simp only [m12010,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v4 ∧ v3 = v2)))
  apply equiv (Rayo55.L8 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1.symm⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2.symm,h2.2.1,h2.1⟩

-- Case 12011
def m12011 : Block := .mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨3,1,false⟩] []]]
theorem avoid12011 : Avoids (S := S) m12011.holds := by
  rw [← Block.form_holds]
  simp only [m12011,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v4 ∧ v2 ∈ᵥ v3)))
  apply equiv (Rayo55.L4 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12012
def m12012 : Block := .mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,3,false⟩,⟨3,0,false⟩] []]]
theorem avoid12012 : Avoids (S := S) m12012.holds := by
  rw [← Block.form_holds]
  simp only [m12012,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v2 ∧ v2 ∈ᵥ v4)))
  apply equiv (Rayo55.L9 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12013
def m12013 : Block := .mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,3,true⟩,⟨3,0,false⟩] []]]
theorem avoid12013 : Avoids (S := S) m12013.holds := by
  rw [← Block.form_holds]
  simp only [m12013,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 = v2 ∧ v2 ∈ᵥ v4)))
  apply equiv (Rayo55.L7 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.1.symm,h2.2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1.symm,h2.2.2,h2.1⟩

-- Case 12014
def m12014 : Block := .mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,3,true⟩,⟨4,0,false⟩] []]]
theorem avoid12014 : Avoids (S := S) m12014.holds := by
  rw [← Block.form_holds]
  simp only [m12014,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 = v2 ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L5 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1.symm,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2,h2.2.1.symm,h2.1⟩

-- Case 12015
def m12015 : Block := .mk 3 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,3,false⟩,⟨3,2,false⟩,⟨4,0,false⟩] []]]
theorem avoid12015 : Avoids (S := S) m12015.holds := by
  rw [← Block.form_holds]
  simp only [m12015,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ ¬(v1 ∈ᵥ v3 ∧ v3 ∈ᵥ v2 ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L19 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,v3,h0⟩
    refine ⟨v1,v2,v3,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v3,v2,v1,h0⟩
    refine ⟨v3,v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12016
def m12016 : Block := .mk 3 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨3,1,false⟩,⟨3,2,false⟩,⟨4,0,false⟩] []]]
theorem avoid12016 : Avoids (S := S) m12016.holds := by
  rw [← Block.form_holds]
  simp only [m12016,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ ¬(v3 ∈ᵥ v1 ∧ v3 ∈ᵥ v2 ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L18 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,v3,h0⟩
    refine ⟨v3,v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v3,v2,v1,h0⟩
    refine ⟨v2,v1,v3,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12017
def m12017 : Block := .mk 3 [⟨0,1,false⟩,⟨0,2,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨3,2,false⟩,⟨4,0,false⟩] []]]
theorem avoid12017 : Avoids (S := S) m12017.holds := by
  rw [← Block.form_holds]
  simp only [m12017,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ v1 ∈ᵥ v3 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ ¬(v3 ∈ᵥ v2 ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L22 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,v3,h0⟩
    refine ⟨v2,v1,v3,?_⟩
    refine ⟨h0.1,h0.2.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v3,v2,v1,h0⟩
    refine ⟨v2,v3,v1,?_⟩
    refine ⟨h0.1,h0.2.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩

-- Case 12018
def m12018 : Block := .mk 3 [⟨0,1,false⟩,⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨2,3,false⟩,⟨4,0,false⟩] []]]
theorem avoid12018 : Avoids (S := S) m12018.holds := by
  rw [← Block.form_holds]
  simp only [m12018,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ v1 ∈ᵥ v3 ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ ¬(v2 ∈ᵥ v3 ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L22 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,v3,h0⟩
    refine ⟨v1,v2,v3,?_⟩
    refine ⟨h0.2.1,h0.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v3,v2,v1,h0⟩
    refine ⟨v3,v2,v1,?_⟩
    refine ⟨h0.2.1,h0.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩

-- Case 12019
def m12019 : Block := .mk 3 [⟨0,1,false⟩,⟨1,2,false⟩] [.mk 1 [⟨0,3,false⟩] [.mk 0 [⟨1,3,false⟩,⟨4,0,false⟩] []]]
theorem avoid12019 : Avoids (S := S) m12019.holds := by
  rw [← Block.form_holds]
  simp only [m12019,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ v2 ∈ᵥ v3 ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ ¬(v1 ∈ᵥ v3 ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L21 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,v3,h0⟩
    refine ⟨v1,v3,v2,?_⟩
    refine ⟨h0.1,h0.2.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v3,v2,v1,h0⟩
    refine ⟨v3,v1,v2,?_⟩
    refine ⟨h0.1,h0.2.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩

-- Case 12020
def m12020 : Block := .mk 3 [⟨0,1,false⟩,⟨2,0,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨3,2,false⟩,⟨4,0,false⟩] []]]
theorem avoid12020 : Avoids (S := S) m12020.holds := by
  rw [← Block.form_holds]
  simp only [m12020,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ ¬(v3 ∈ᵥ v2 ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L21 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,v3,h0⟩
    refine ⟨v2,v1,v3,?_⟩
    refine ⟨h0.2.1,h0.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v3,v2,v1,h0⟩
    refine ⟨v2,v3,v1,?_⟩
    refine ⟨h0.2.1,h0.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩

-- Case 12021
def m12021 : Block := .mk 3 [⟨0,1,false⟩,⟨2,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨1,3,false⟩,⟨4,0,false⟩] []]]
theorem avoid12021 : Avoids (S := S) m12021.holds := by
  rw [← Block.form_holds]
  simp only [m12021,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ ¬(v1 ∈ᵥ v3 ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L20 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,v3,h0⟩
    refine ⟨v1,v3,v2,?_⟩
    refine ⟨h0.2.1,h0.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v3,v2,v1,h0⟩
    refine ⟨v3,v1,v2,?_⟩
    refine ⟨h0.2.1,h0.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩

-- Case 12022
def m12022 : Block := .mk 3 [⟨0,1,false⟩,⟨2,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨3,1,false⟩,⟨4,0,false⟩] []]]
theorem avoid12022 : Avoids (S := S) m12022.holds := by
  rw [← Block.form_holds]
  simp only [m12022,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ ¬(v3 ∈ᵥ v1 ∧ x ∈ᵥ v4)))
  apply equiv (Rayo55.L20 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,v3,h0⟩
    refine ⟨v2,v3,v1,?_⟩
    refine ⟨h0.1,h0.2.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v3,v2,v1,h0⟩
    refine ⟨v1,v3,v2,?_⟩
    refine ⟨h0.1,h0.2.1,?_⟩
    refine mt ?_ h0.2.2
    rintro ⟨v4,h1⟩
    refine ⟨v4,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    intro h2
    refine ⟨h2.2,h2.1⟩

-- Case 12023
def m12023 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,1,false⟩,⟨1,3,false⟩,⟨2,0,false⟩] []]]]
theorem avoid12023 : Avoids (S := S) m12023.holds := by
  rw [← Block.form_holds]
  simp only [m12023,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v1 ∧ v2 ∈ᵥ v3))))
  apply equiv (Rayo55.B2 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,v3,h3⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v3,v4,h3⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩

-- Case 12024
def m12024 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,2,false⟩,⟨1,3,false⟩,⟨2,1,false⟩] []]]]
theorem avoid12024 : Avoids (S := S) m12024.holds := by
  rw [← Block.form_holds]
  simp only [m12024,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v2 ∧ v4 ∈ᵥ v1 ∧ v2 ∈ᵥ v4))))
  apply equiv (Rayo55.B0 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,v3,h3⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v3,v4,h3⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩

-- Case 12025
def m12025 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,3,false⟩,⟨1,0,false⟩,⟨2,1,false⟩] []]]]
theorem avoid12025 : Avoids (S := S) m12025.holds := by
  rw [← Block.form_holds]
  simp only [m12025,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v4))))
  apply equiv (Rayo55.B2 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,v3,h3⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h3.2.2,h3.1,h3.2.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v3,v4,h3⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h3.2.1,h3.2.2,h3.1⟩

-- Case 12026
def m12026 : Block := .mk 0 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 2 [⟨0,3,false⟩,⟨1,2,false⟩,⟨2,0,false⟩] []]]]
theorem avoid12026 : Avoids (S := S) m12026.holds := by
  rw [← Block.form_holds]
  simp only [m12026,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, v2 ∈ᵥ v1 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v2 ∧ v2 ∈ᵥ v3))))
  apply equiv (Rayo55.B0 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,v3,h3⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h3.2.2,h3.1,h3.2.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,h1⟩
    refine ⟨v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v2,h2⟩
    refine ⟨v2,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v3,v4,h3⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h3.2.1,h3.2.2,h3.1⟩

-- Case 12027
def m12027 : Block := .mk 0 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨0,4,false⟩,⟨4,1,false⟩] []]]]
theorem avoid12027 : Avoids (S := S) m12027.holds := by
  rw [← Block.form_holds]
  simp only [m12027,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v4 ∈ᵥ x ∧ x ∈ᵥ v3))))
  apply equiv (Rayo55.B12 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩

-- Case 12028
def m12028 : Block := .mk 0 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩,⟨1,4,true⟩] []]]]
theorem avoid12028 : Avoids (S := S) m12028.holds := by
  rw [← Block.form_holds]
  simp only [m12028,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4 ∧ v3 = x))))
  apply equiv (Rayo55.B15 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2.symm,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1.symm⟩

-- Case 12029
def m12029 : Block := .mk 0 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩,⟨4,1,false⟩] []]]]
theorem avoid12029 : Avoids (S := S) m12029.holds := by
  rw [← Block.form_holds]
  simp only [m12029,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4 ∧ x ∈ᵥ v3))))
  apply equiv (Rayo55.B11 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩

-- Case 12030
def m12030 : Block := .mk 0 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,4,false⟩,⟨4,0,false⟩] []]]]
theorem avoid12030 : Avoids (S := S) m12030.holds := by
  rw [← Block.form_holds]
  simp only [m12030,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ x ∧ x ∈ᵥ v4))))
  apply equiv (Rayo55.B16 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩

-- Case 12031
def m12031 : Block := .mk 0 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,4,true⟩,⟨2,0,false⟩] []]]]
theorem avoid12031 : Avoids (S := S) m12031.holds := by
  rw [← Block.form_holds]
  simp only [m12031,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 = x ∧ v1 ∈ᵥ v4))))
  apply equiv (Rayo55.B14 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.1.symm,h3.2.2,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.1.symm,h3.2.1⟩

-- Case 12032
def m12032 : Block := .mk 0 [] [.mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,4,true⟩,⟨4,0,false⟩] []]]]
theorem avoid12032 : Avoids (S := S) m12032.holds := by
  rw [← Block.form_holds]
  simp only [m12032,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 = x ∧ x ∈ᵥ v4))))
  apply equiv (Rayo55.B13 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.1.symm,h3.2.2,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.1.symm,h3.2.1⟩

-- Case 12033
def m12033 : Block := .mk 0 [] [.mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,1,false⟩,⟨0,3,false⟩,⟨2,3,false⟩] []]]]
theorem avoid12033 : Avoids (S := S) m12033.holds := by
  rw [← Block.form_holds]
  simp only [m12033,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v4 ∈ᵥ v2 ∧ v1 ∈ᵥ v2))))
  apply equiv (Rayo55.B10 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩

-- Case 12034
def m12034 : Block := .mk 0 [] [.mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,1,false⟩,⟨1,3,false⟩,⟨2,3,false⟩] []]]]
theorem avoid12034 : Avoids (S := S) m12034.holds := by
  rw [← Block.form_holds]
  simp only [m12034,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v2 ∧ v1 ∈ᵥ v2))))
  apply equiv (Rayo55.B9 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩

-- Case 12035
def m12035 : Block := .mk 0 [] [.mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨1,3,true⟩] []]]]
theorem avoid12035 : Avoids (S := S) m12035.holds := by
  rw [← Block.form_holds]
  simp only [m12035,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v4 ∧ v3 = v2))))
  apply equiv (Rayo55.B7 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2.symm,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1.symm⟩

-- Case 12036
def m12036 : Block := .mk 0 [] [.mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,0,false⟩,⟨3,1,false⟩] []]]]
theorem avoid12036 : Avoids (S := S) m12036.holds := by
  rw [← Block.form_holds]
  simp only [m12036,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v4 ∧ v2 ∈ᵥ v3))))
  apply equiv (Rayo55.B3 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩

-- Case 12037
def m12037 : Block := .mk 0 [] [.mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,3,false⟩,⟨3,0,false⟩] []]]]
theorem avoid12037 : Avoids (S := S) m12037.holds := by
  rw [← Block.form_holds]
  simp only [m12037,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 ∈ᵥ v2 ∧ v2 ∈ᵥ v4))))
  apply equiv (Rayo55.B8 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1,h3.1⟩

-- Case 12038
def m12038 : Block := .mk 0 [] [.mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,3,true⟩,⟨3,0,false⟩] []]]]
theorem avoid12038 : Avoids (S := S) m12038.holds := by
  rw [← Block.form_holds]
  simp only [m12038,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 = v2 ∧ v2 ∈ᵥ v4))))
  apply equiv (Rayo55.B6 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.1.symm,h3.2.2,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.1.symm,h3.2.1⟩

-- Case 12039
def m12039 : Block := .mk 0 [] [.mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩,⟨1,3,true⟩,⟨4,0,false⟩] []]]]
theorem avoid12039 : Avoids (S := S) m12039.holds := by
  rw [← Block.form_holds]
  simp only [m12039,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v3, v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ v3 = v2 ∧ x ∈ᵥ v4))))
  apply equiv (Rayo55.B5 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v2,v1,h1⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1.symm,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,h1⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2.2,h3.2.1.symm,h3.1⟩

-- Case 12040
def m12040 : Block := .mk 0 [] [.mk 3 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨0,3,false⟩,⟨0,4,true⟩,⟨2,3,false⟩] []]]]
theorem avoid12040 : Avoids (S := S) m12040.holds := by
  rw [← Block.form_holds]
  simp only [m12040,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ ¬(v4 ∈ᵥ v3 ∧ v4 = x ∧ v2 ∈ᵥ v3))))
  apply equiv (Rayo55.B28 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v3,v2,v1,h1⟩
    refine ⟨v3,v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.2.1.symm,h3.2.2,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,v3,h1⟩
    refine ⟨v1,v2,v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.2.2,h3.1.symm,h3.2.1⟩

-- Case 12041
def m12041 : Block := .mk 0 [] [.mk 3 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 0 [⟨0,3,false⟩,⟨2,3,false⟩,⟨4,0,false⟩] []]]]
theorem avoid12041 : Avoids (S := S) m12041.holds := by
  rw [← Block.form_holds]
  simp only [m12041,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ ¬(v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v3 ∧ x ∈ᵥ v4))))
  apply equiv (Rayo55.B26 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v3,v2,v1,h1⟩
    refine ⟨v3,v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.2.2,h3.2.1,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,v3,h1⟩
    refine ⟨v1,v2,v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.2.2,h3.2.1,h3.1⟩

-- Case 12042
def m12042 : Block := .mk 0 [] [.mk 3 [⟨3,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩,⟨0,3,true⟩,⟨1,2,false⟩] []]]]
theorem avoid12042 : Avoids (S := S) m12042.holds := by
  rw [← Block.form_holds]
  simp only [m12042,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v3 v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ ¬(v4 ∈ᵥ v2 ∧ v4 = v3 ∧ v1 ∈ᵥ v2))))
  apply equiv (Rayo55.B21 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v3,v2,v1,h1⟩
    refine ⟨v3,v2,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.2.1.symm,h3.2.2,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,v3,h1⟩
    refine ⟨v1,v2,v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.2.2,h3.1.symm,h3.2.1⟩

-- Case 12043
def m12043 : Block := .mk 0 [] [.mk 3 [⟨3,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,false⟩,⟨1,2,false⟩,⟨3,0,false⟩] []]]]
theorem avoid12043 : Avoids (S := S) m12043.holds := by
  rw [← Block.form_holds]
  simp only [m12043,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v3 v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ ¬(v4 ∈ᵥ v2 ∧ v1 ∈ᵥ v2 ∧ v3 ∈ᵥ v4))))
  apply equiv (Rayo55.B18 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v3,v2,v1,h1⟩
    refine ⟨v2,v1,v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.2.1,h3.2.2,h3.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,v3,h1⟩
    refine ⟨v3,v1,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.2.2,h3.1,h3.2.1⟩

-- Case 12044
def m12044 : Block := .mk 0 [] [.mk 3 [⟨3,0,false⟩] [.mk 1 [⟨0,1,false⟩] [.mk 0 [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,3,false⟩] []]]]
theorem avoid12044 : Avoids (S := S) m12044.holds := by
  rw [← Block.form_holds]
  simp only [m12044,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ¬(∃ v3 v2 v1, x ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v1 ∧ ¬(v4 = v2 ∧ v4 ∈ᵥ v3 ∧ v1 ∈ᵥ v3))))
  apply equiv (Rayo55.B21 (S := S))
  intro x
  constructor
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v3,v2,v1,h1⟩
    refine ⟨v2,v3,v1,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.1.symm,h3.2.2,h3.2.1⟩
  ·
    intro h0
    refine mt ?_ h0
    rintro ⟨v1,v2,v3,h1⟩
    refine ⟨v2,v1,v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.1,?_⟩
    refine mt ?_ h2.2
    intro h3
    refine ⟨h3.1.symm,h3.2.2,h3.2.1⟩

-- Case 12045
def m12045 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨0,3,false⟩,⟨1,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,2,true⟩] []]]]
theorem avoid12045 : Avoids (S := S) m12045.holds := by
  rw [← Block.form_holds]
  simp only [m12045,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v1 ∧ x ∈ᵥ v3 ∧ ¬(v3 = v2))))
  apply equiv (Rayo55.B31 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2.1,h2.2.1,h2.2.2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3.symm
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.1,h2.1,h2.2.2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3.symm

-- Case 12046
def m12046 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨0,3,false⟩,⟨1,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨2,1,false⟩] []]]]
theorem avoid12046 : Avoids (S := S) m12046.holds := by
  rw [← Block.form_holds]
  simp only [m12046,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v1 ∧ x ∈ᵥ v3 ∧ ¬(v2 ∈ᵥ v4))))
  apply equiv (Rayo55.B32 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3

-- Case 12047
def m12047 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨1,3,false⟩,⟨4,0,false⟩,⟨4,3,false⟩] [.mk 0 [⟨2,1,false⟩] []]]]
theorem avoid12047 : Avoids (S := S) m12047.holds := by
  rw [← Block.form_holds]
  simp only [m12047,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v1 ∧ x ∈ᵥ v3 ∧ x ∈ᵥ v1 ∧ ¬(v2 ∈ᵥ v4))))
  apply equiv (Rayo55.B30 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3

-- Case 12048
def m12048 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,3,false⟩,⟨1,0,false⟩,⟨1,3,false⟩,⟨4,1,false⟩] [.mk 0 [⟨1,2,true⟩] []]]]
theorem avoid12048 : Avoids (S := S) m12048.holds := by
  rw [← Block.form_holds]
  simp only [m12048,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v3 ∧ v4 ∈ᵥ v1 ∧ x ∈ᵥ v4 ∧ ¬(v4 = v2))))
  apply equiv (Rayo55.B31 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3.symm
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3.symm

-- Case 12049
def m12049 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,3,false⟩,⟨1,0,false⟩,⟨1,3,false⟩,⟨4,1,false⟩] [.mk 0 [⟨2,0,false⟩] []]]]
theorem avoid12049 : Avoids (S := S) m12049.holds := by
  rw [← Block.form_holds]
  simp only [m12049,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v3 ∧ v4 ∈ᵥ v1 ∧ x ∈ᵥ v4 ∧ ¬(v2 ∈ᵥ v3))))
  apply equiv (Rayo55.B32 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.1,h2.2.2.2.1,h2.2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.2.1,h2.1,h2.2.2.1,h2.2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3

-- Case 12050
def m12050 : Block := .mk 1 [] [.mk 1 [] [.mk 2 [⟨0,3,false⟩,⟨1,0,false⟩,⟨4,1,false⟩,⟨4,3,false⟩] [.mk 0 [⟨2,0,false⟩] []]]]
theorem avoid12050 : Avoids (S := S) m12050.holds := by
  rw [← Block.form_holds]
  simp only [m12050,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v3 ∧ x ∈ᵥ v4 ∧ x ∈ᵥ v1 ∧ ¬(v2 ∈ᵥ v3))))
  apply equiv (Rayo55.B30 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2.1,h2.2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.2.1,h2.1,h2.2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3

-- Case 12051
def m12051 : Block := .mk 1 [] [.mk 1 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩,⟨0,2,false⟩] [.mk 1 [⟨0,1,false⟩,⟨0,2,false⟩] []]]]
theorem avoid12051 : Avoids (S := S) m12051.holds := by
  rw [← Block.form_holds]
  simp only [m12051,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, x ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ v3 ∈ᵥ v1 ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v4 ∈ᵥ v2))))
  apply equiv (Rayo55.B29 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2,h3.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,h2⟩
    refine ⟨v3,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    rintro ⟨v4,h3⟩
    refine ⟨v4,?_⟩
    refine ⟨h3.2,h3.1⟩

-- Case 12052
def m12052 : Block := .mk 1 [] [.mk 1 [⟨1,0,false⟩] [.mk 2 [⟨0,1,false⟩,⟨1,4,false⟩,⟨3,0,false⟩] [.mk 0 [⟨2,4,false⟩] []]]]
theorem avoid12052 : Avoids (S := S) m12052.holds := by
  rw [← Block.form_holds]
  simp only [m12052,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, v1 ∈ᵥ v2 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v4 ∈ᵥ x ∧ v1 ∈ᵥ v3 ∧ ¬(v2 ∈ᵥ x))))
  apply equiv (Rayo55.B35 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3

-- Case 12053
def m12053 : Block := .mk 1 [] [.mk 1 [⟨1,0,false⟩] [.mk 2 [⟨0,3,false⟩,⟨1,4,false⟩,⟨3,1,false⟩] [.mk 0 [⟨2,4,false⟩] []]]]
theorem avoid12053 : Avoids (S := S) m12053.holds := by
  rw [← Block.form_holds]
  simp only [m12053,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, v1 ∈ᵥ v2 ∧ ¬(∃ v4 v3, v3 ∈ᵥ v1 ∧ v4 ∈ᵥ x ∧ v1 ∈ᵥ v4 ∧ ¬(v2 ∈ᵥ x))))
  apply equiv (Rayo55.B33 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3

-- Case 12054
def m12054 : Block := .mk 1 [] [.mk 1 [⟨1,0,false⟩] [.mk 2 [⟨0,4,false⟩,⟨1,0,false⟩,⟨3,1,false⟩] [.mk 0 [⟨2,4,false⟩] []]]]
theorem avoid12054 : Avoids (S := S) m12054.holds := by
  rw [← Block.form_holds]
  simp only [m12054,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, v1 ∈ᵥ v2 ∧ ¬(∃ v4 v3, v3 ∈ᵥ x ∧ v4 ∈ᵥ v3 ∧ v1 ∈ᵥ v4 ∧ ¬(v2 ∈ᵥ x))))
  apply equiv (Rayo55.B35 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.1,h2.2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.1,h2.1,h2.2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3

-- Case 12055
def m12055 : Block := .mk 1 [] [.mk 1 [⟨1,0,false⟩] [.mk 2 [⟨0,4,false⟩,⟨1,3,false⟩,⟨3,0,false⟩] [.mk 0 [⟨2,4,false⟩] []]]]
theorem avoid12055 : Avoids (S := S) m12055.holds := by
  rw [← Block.form_holds]
  simp only [m12055,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v2, v1 ∈ᵥ v2 ∧ ¬(∃ v4 v3, v3 ∈ᵥ x ∧ v4 ∈ᵥ v1 ∧ v1 ∈ᵥ v3 ∧ ¬(v2 ∈ᵥ x))))
  apply equiv (Rayo55.B33 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.1,h2.2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.1,h2.1,h2.2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3

-- Case 12056
def m12056 : Block := .mk 1 [] [.mk 2 [⟨2,0,false⟩] [.mk 1 [⟨0,1,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,2,false⟩,⟨2,1,false⟩] []]]]
theorem avoid12056 : Avoids (S := S) m12056.holds := by
  rw [← Block.form_holds]
  simp only [m12056,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v3 v2, v1 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ x ∈ᵥ v4 ∧ ¬(v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v2))))
  apply equiv (Rayo55.B38 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,v2,h1⟩
    refine ⟨v3,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    refine ⟨h3.2,h3.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,v3,h1⟩
    refine ⟨v2,v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    refine ⟨h3.2,h3.1⟩

-- Case 12057
def m12057 : Block := .mk 1 [] [.mk 2 [⟨3,0,false⟩] [.mk 1 [⟨0,1,false⟩,⟨3,0,false⟩] [.mk 0 [⟨0,2,false⟩,⟨2,1,false⟩] []]]]
theorem avoid12057 : Avoids (S := S) m12057.holds := by
  rw [← Block.form_holds]
  simp only [m12057,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, ¬(∃ v3 v2, x ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v1 ∈ᵥ v4 ∧ ¬(v4 ∈ᵥ v3 ∧ v3 ∈ᵥ v2))))
  apply equiv (Rayo55.B37 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,v2,h1⟩
    refine ⟨v3,v2,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    refine ⟨h3.2,h3.1⟩
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v2,v3,h1⟩
    refine ⟨v2,v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    refine ⟨h3.2,h3.1⟩

-- Case 12058
def m12058 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [] [.mk 2 [⟨0,1,false⟩,⟨1,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨2,1,false⟩] []]]]
theorem avoid12058 : Avoids (S := S) m12058.holds := by
  rw [← Block.form_holds]
  simp only [m12058,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v4 ∧ v4 ∈ᵥ v1 ∧ x ∈ᵥ v3 ∧ ¬(v2 ∈ᵥ v4))))
  apply equiv (Rayo55.B36 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3

-- Case 12059
def m12059 : Block := .mk 1 [⟨1,0,false⟩] [.mk 1 [] [.mk 2 [⟨0,3,false⟩,⟨1,0,false⟩,⟨4,1,false⟩] [.mk 0 [⟨2,0,false⟩] []]]]
theorem avoid12059 : Avoids (S := S) m12059.holds := by
  rw [← Block.form_holds]
  simp only [m12059,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v1, x ∈ᵥ v1 ∧ ¬(∃ v2, ¬(∃ v4 v3, v3 ∈ᵥ v1 ∧ v4 ∈ᵥ v3 ∧ x ∈ᵥ v4 ∧ ¬(v2 ∈ᵥ v3))))
  apply equiv (Rayo55.B36 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v3,v4,h2⟩
    refine ⟨v4,v3,?_⟩
    refine ⟨h2.2.1,h2.2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v1,h0⟩
    refine ⟨v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v2,h1⟩
    refine ⟨v2,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,v3,h2⟩
    refine ⟨v3,v4,?_⟩
    refine ⟨h2.2.2.1,h2.1,h2.2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3

-- Case 12060
def m12060 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨3,2,false⟩,⟨4,2,false⟩] []]]
theorem avoid12060 : Avoids (S := S) m12060.holds := by
  rw [← Block.form_holds]
  simp only [m12060,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ v1 ∧ v1 ∈ᵥ v2) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v1 ∧ x ∈ᵥ v1)))
  apply equiv (Rayo55.B77 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12061
def m12061 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨3,2,false⟩,⟨4,3,false⟩] []]]
theorem avoid12061 : Avoids (S := S) m12061.holds := by
  rw [← Block.form_holds]
  simp only [m12061,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ v1 ∧ v1 ∈ᵥ v2) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v1 ∧ x ∈ᵥ v2)))
  apply equiv (Rayo55.B80 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12062
def m12062 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩,⟨4,2,false⟩] []]]
theorem avoid12062 : Avoids (S := S) m12062.holds := by
  rw [← Block.form_holds]
  simp only [m12062,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ v1 ∧ v2 ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v1 ∈ᵥ v2 ∧ x ∈ᵥ v1)))
  apply equiv (Rayo55.B76 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12063
def m12063 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩,⟨4,3,false⟩] []]]
theorem avoid12063 : Avoids (S := S) m12063.holds := by
  rw [← Block.form_holds]
  simp only [m12063,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ v1 ∧ v2 ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v1 ∈ᵥ v2 ∧ x ∈ᵥ v2)))
  apply equiv (Rayo55.B79 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12064
def m12064 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,3,false⟩,⟨1,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨3,2,false⟩,⟨4,2,false⟩] []]]
theorem avoid12064 : Avoids (S := S) m12064.holds := by
  rw [← Block.form_holds]
  simp only [m12064,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ x ∧ v1 ∈ᵥ v2) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v1 ∧ x ∈ᵥ v1)))
  apply equiv (Rayo55.B78 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12065
def m12065 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,3,false⟩,⟨1,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨3,2,false⟩,⟨4,3,false⟩] []]]
theorem avoid12065 : Avoids (S := S) m12065.holds := by
  rw [← Block.form_holds]
  simp only [m12065,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ x ∧ v1 ∈ᵥ v2) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v1 ∧ x ∈ᵥ v2)))
  apply equiv (Rayo55.B75 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2.2,h2.2.1,h2.1⟩

-- Case 12066
def m12066 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨3,2,false⟩] []]]
theorem avoid12066 : Avoids (S := S) m12066.holds := by
  rw [← Block.form_holds]
  simp only [m12066,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ v1 ∧ v1 ∈ᵥ v2 ∧ x ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v1)))
  apply equiv (Rayo55.B74 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩

-- Case 12067
def m12067 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨1,2,false⟩,⟨3,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨3,2,false⟩] []]]
theorem avoid12067 : Avoids (S := S) m12067.holds := by
  rw [← Block.form_holds]
  simp only [m12067,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ v1 ∧ v1 ∈ᵥ v2 ∧ x ∈ᵥ v2) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v1)))
  apply equiv (Rayo55.B71 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩

-- Case 12068
def m12068 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩,⟨3,1,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩] []]]
theorem avoid12068 : Avoids (S := S) m12068.holds := by
  rw [← Block.form_holds]
  simp only [m12068,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ v1 ∧ v2 ∈ᵥ v1 ∧ x ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v1 ∈ᵥ v2)))
  apply equiv (Rayo55.B70 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩

-- Case 12069
def m12069 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,1,false⟩,⟨2,1,false⟩,⟨3,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨2,3,false⟩] []]]
theorem avoid12069 : Avoids (S := S) m12069.holds := by
  rw [← Block.form_holds]
  simp only [m12069,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ v1 ∧ v2 ∈ᵥ v1 ∧ x ∈ᵥ v2) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v1 ∈ᵥ v2)))
  apply equiv (Rayo55.B72 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩

-- Case 12070
def m12070 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨3,2,false⟩] []]]
theorem avoid12070 : Avoids (S := S) m12070.holds := by
  rw [← Block.form_holds]
  simp only [m12070,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ x ∧ v1 ∈ᵥ v2 ∧ x ∈ᵥ v1) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v1)))
  apply equiv (Rayo55.B73 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩

-- Case 12071
def m12071 : Block := .mk 2 [] [.mk 1 [] [.mk 0 [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,2,false⟩] [],.mk 1 [⟨0,1,false⟩,⟨3,2,false⟩] []]]
theorem avoid12071 : Avoids (S := S) m12071.holds := by
  rw [← Block.form_holds]
  simp only [m12071,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(v3 ∈ᵥ x ∧ v1 ∈ᵥ v2 ∧ x ∈ᵥ v2) ∧ ¬(∃ v4, v4 ∈ᵥ v3 ∧ v2 ∈ᵥ v1)))
  apply equiv (Rayo55.B69 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩
    · refine mt ?_ h1.1
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨?_,?_⟩
    · refine mt ?_ h1.2
      intro h2
      refine ⟨h2.2.2,h2.2.1,h2.1⟩
    · refine mt ?_ h1.1
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩

-- Case 12072
def m12072 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩,⟨2,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,1,true⟩] []]]]
theorem avoid12072 : Avoids (S := S) m12072.holds := by
  rw [← Block.form_holds]
  simp only [m12072,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(∃ v4, v4 ∈ᵥ v1 ∧ v4 ∈ᵥ v2 ∧ v1 ∈ᵥ v2 ∧ x ∈ᵥ v4 ∧ ¬(v4 = v3))))
  apply equiv (Rayo55.B39 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3.symm
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3.symm

-- Case 12073
def m12073 : Block := .mk 2 [] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩,⟨3,2,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,1,true⟩] []]]]
theorem avoid12073 : Avoids (S := S) m12073.holds := by
  rw [← Block.form_holds]
  simp only [m12073,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, ¬(∃ v4, v4 ∈ᵥ v1 ∧ v4 ∈ᵥ v2 ∧ v2 ∈ᵥ v1 ∧ x ∈ᵥ v4 ∧ ¬(v4 = v3))))
  apply equiv (Rayo55.B39 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2.1,h2.2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3.symm
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2.2.1,h2.2.2.1,h2.1,h2.2.1,?_⟩
    refine mt ?_ h2.2.2.2.2
    intro h3
    exact h3.symm

-- Case 12074
def m12074 : Block := .mk 2 [] [.mk 1 [⟨1,0,false⟩] [.mk 1 [⟨0,4,false⟩,⟨2,0,false⟩,⟨3,2,false⟩] [.mk 0 [⟨1,4,false⟩] []]]]
theorem avoid12074 : Avoids (S := S) m12074.holds := by
  rw [← Block.form_holds]
  simp only [m12074,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, ¬(∃ v3, v1 ∈ᵥ v3 ∧ ¬(∃ v4, v4 ∈ᵥ x ∧ v1 ∈ᵥ v4 ∧ v2 ∈ᵥ v1 ∧ ¬(v3 ∈ᵥ x))))
  apply equiv (Rayo55.B40 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v2,v1,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2.1,h2.1,h2.2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v1,v2,?_⟩
    refine mt ?_ h0
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3

-- Case 12075
def m12075 : Block := .mk 2 [⟨0,1,false⟩] [.mk 0 [⟨2,1,false⟩] [],.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩] []]]
theorem avoid12075 : Avoids (S := S) m12075.holds := by
  rw [← Block.form_holds]
  simp only [m12075,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(x ∈ᵥ v2) ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4)))
  apply equiv (Rayo55.B82 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_,?_⟩
    · refine mt ?_ h0.2.1
      intro h1
      exact h1
    · refine mt ?_ h0.2.2
      rintro ⟨v3,h1⟩
      refine ⟨v3,?_⟩
      refine ⟨h1.1,?_⟩
      refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_,?_⟩
    · refine mt ?_ h0.2.1
      intro h1
      exact h1
    · refine mt ?_ h0.2.2
      rintro ⟨v3,h1⟩
      refine ⟨v3,?_⟩
      refine ⟨h1.1,?_⟩
      refine mt ?_ h1.2
      rintro ⟨v4,h2⟩
      refine ⟨v4,?_⟩
      refine ⟨h2.2,h2.1⟩

-- Case 12076
def m12076 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [] [.mk 1 [⟨0,2,false⟩,⟨0,3,false⟩,⟨4,0,false⟩] [.mk 0 [⟨0,1,true⟩] []]]]
theorem avoid12076 : Avoids (S := S) m12076.holds := by
  rw [← Block.form_holds]
  simp only [m12076,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, ¬(∃ v4, v4 ∈ᵥ v1 ∧ v4 ∈ᵥ v2 ∧ x ∈ᵥ v4 ∧ ¬(v4 = v3))))
  apply equiv (Rayo55.B41 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3.symm
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine mt ?_ h1
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.2.1,h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2.2
    intro h3
    exact h3.symm

-- Case 12077
def m12077 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩] [.mk 0 [⟨1,4,true⟩] []]]]
theorem avoid12077 : Avoids (S := S) m12077.holds := by
  rw [← Block.form_holds]
  simp only [m12077,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4 ∧ ¬(v3 = x))))
  apply equiv (Rayo55.B45 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    exact h3.symm
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    exact h3.symm

-- Case 12078
def m12078 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩] [.mk 0 [⟨4,0,false⟩] []]]]
theorem avoid12078 : Avoids (S := S) m12078.holds := by
  rw [← Block.form_holds]
  simp only [m12078,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4 ∧ ¬(x ∈ᵥ v4))))
  apply equiv (Rayo55.B46 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    exact h3

-- Case 12079
def m12079 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩] [.mk 0 [⟨4,1,false⟩] []]]]
theorem avoid12079 : Avoids (S := S) m12079.holds := by
  rw [← Block.form_holds]
  simp only [m12079,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4 ∧ ¬(x ∈ᵥ v3))))
  apply equiv (Rayo55.B44 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    exact h3

-- Case 12080
def m12080 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨0,2,false⟩] [.mk 1 [⟨0,3,false⟩,⟨1,0,false⟩] [.mk 0 [⟨4,3,false⟩] []]]]
theorem avoid12080 : Avoids (S := S) m12080.holds := by
  rw [← Block.form_holds]
  simp only [m12080,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v3 ∈ᵥ v2 ∧ ¬(∃ v4, v4 ∈ᵥ v2 ∧ v3 ∈ᵥ v4 ∧ ¬(x ∈ᵥ v2))))
  apply equiv (Rayo55.B43 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    exact h3

-- Case 12081
def m12081 : Block := .mk 2 [⟨0,1,false⟩] [.mk 1 [⟨2,0,false⟩] [.mk 1 [⟨0,4,false⟩,⟨3,0,false⟩] [.mk 0 [⟨1,4,false⟩] []]]]
theorem avoid12081 : Avoids (S := S) m12081.holds := by
  rw [← Block.form_holds]
  simp only [m12081,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v3, v2 ∈ᵥ v3 ∧ ¬(∃ v4, v4 ∈ᵥ x ∧ v2 ∈ᵥ v4 ∧ ¬(v3 ∈ᵥ x))))
  apply equiv (Rayo55.B42 (S := S))
  intro x
  constructor
  ·
    rintro ⟨v1,v2,h0⟩
    refine ⟨v1,v2,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    exact h3
  ·
    rintro ⟨v2,v1,h0⟩
    refine ⟨v2,v1,?_⟩
    refine ⟨h0.1,?_⟩
    refine mt ?_ h0.2
    rintro ⟨v3,h1⟩
    refine ⟨v3,?_⟩
    refine ⟨h1.1,?_⟩
    refine mt ?_ h1.2
    rintro ⟨v4,h2⟩
    refine ⟨v4,?_⟩
    refine ⟨h2.2.1,h2.1,?_⟩
    refine mt ?_ h2.2.2
    intro h3
    exact h3

-- Case 12082
def m12082 : Block := .mk 3 [⟨0,1,false⟩] [.mk 1 [⟨3,0,false⟩] [.mk 0 [⟨2,4,false⟩,⟨3,1,false⟩] [.mk 0 [⟨0,4,false⟩] []]]]
theorem avoid12082 : Avoids (S := S) m12082.holds := by
  rw [← Block.form_holds]
  simp only [m12082,Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]
  change Avoids (fun x : S => ∃ v3 v2 v1, v1 ∈ᵥ v2 ∧ ¬(∃ v4, v3 ∈ᵥ v4 ∧ ¬(v2 ∈ᵥ x ∧ v3 ∈ᵥ v1 ∧ ¬(v4 ∈ᵥ x))))
  apply never
  rintro n ⟨c,b,a,ab,h⟩
  have step (d : S) (cd : c ∈ᵥ d) : b ∈ᵥ num (n+2) ∧ c ∈ᵥ a ∧ ¬d ∈ᵥ num (n+2) :=
    Classical.byContradiction fun hn => h ⟨d,cd,hn⟩
  obtain ⟨bx,ca,_⟩ := step (sing c) (self_s c)
  exact (step a ca).2.2 (transitive _ ab bx)

def hand : List Block := [m11923,m11924,m11925,m11926,m11927,m11928,m11929,m11930,m11931,m11932,m11933,m11934,m11935,m11936,m11937,m11938,m11939,m11940,m11941,m11942,m11943,m11944,m11945,m11946,m11947,m11948,m11949,m11950,m11951,m11952,m11953,m11954,m11955,m11956,m11957,m11958,m11959,m11960,m11961,m11962,m11963,m11964,m11965,m11966,m11967,m11968,m11969,m11970,m11971,m11972,m11973,m11974,m11975,m11976,m11977,m11978,m11979,m11980,m11981,m11982,m11983,m11984,m11985,m11986,m11987,m11988,m11989,m11990,m11991,m11992,m11993,m11994,m11995,m11996,m11997,m11998,m11999,m12000,m12001,m12002,m12003,m12004,m12005,m12006,m12007,m12008,m12009,m12010,m12011,m12012,m12013,m12014,m12015,m12016,m12017,m12018,m12019,m12020,m12021,m12022,m12023,m12024,m12025,m12026,m12027,m12028,m12029,m12030,m12031,m12032,m12033,m12034,m12035,m12036,m12037,m12038,m12039,m12040,m12041,m12042,m12043,m12044,m12045,m12046,m12047,m12048,m12049,m12050,m12051,m12052,m12053,m12054,m12055,m12056,m12057,m12058,m12059,m12060,m12061,m12062,m12063,m12064,m12065,m12066,m12067,m12068,m12069,m12070,m12071,m12072,m12073,m12074,m12075,m12076,m12077,m12078,m12079,m12080,m12081,m12082]
theorem hand_checked : ∀ b ∈ hand, Avoids (S := S) b.holds := by
  unfold hand
  refine List.forall_mem_cons.mpr ⟨avoid11923,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11924,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11925,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11926,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11927,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11928,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11929,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11930,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11931,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11932,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11933,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11934,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11935,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11936,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11937,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11938,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11939,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11940,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11941,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11942,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11943,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11944,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11945,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11946,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11947,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11948,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11949,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11950,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11951,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11952,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11953,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11954,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11955,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11956,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11957,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11958,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11959,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11960,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11961,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11962,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11963,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11964,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11965,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11966,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11967,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11968,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11969,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11970,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11971,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11972,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11973,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11974,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11975,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11976,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11977,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11978,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11979,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11980,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11981,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11982,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11983,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11984,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11985,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11986,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11987,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11988,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11989,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11990,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11991,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11992,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11993,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11994,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11995,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11996,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11997,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11998,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid11999,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12000,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12001,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12002,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12003,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12004,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12005,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12006,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12007,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12008,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12009,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12010,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12011,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12012,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12013,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12014,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12015,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12016,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12017,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12018,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12019,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12020,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12021,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12022,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12023,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12024,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12025,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12026,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12027,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12028,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12029,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12030,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12031,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12032,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12033,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12034,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12035,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12036,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12037,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12038,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12039,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12040,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12041,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12042,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12043,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12044,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12045,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12046,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12047,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12048,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12049,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12050,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12051,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12052,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12053,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12054,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12055,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12056,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12057,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12058,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12059,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12060,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12061,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12062,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12063,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12064,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12065,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12066,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12067,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12068,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12069,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12070,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12071,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12072,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12073,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12074,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12075,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12076,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12077,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12078,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12079,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12080,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12081,?_⟩
  refine List.forall_mem_cons.mpr ⟨avoid12082,?_⟩
  simp

end Rayo.Proofs
