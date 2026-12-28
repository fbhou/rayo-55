import Rayo.Matrix

namespace Rayo.Edge.Support
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u}

def active (k : List Bool) (i : Nat) := k[i]?.getD true

def restrict : List Bool → List Bool → List Bool
  | [], _ | _, [] => []
  | b::bs, t::ts => if t then b::restrict bs ts else restrict bs ts

def SameSide (marks : List Bool) : Form → Bool
  | .atom a => active marks a.l == active marks a.r
  | .neg p => SameSide marks p
  | .conj p t => SameSide marks p && SameSide marks t
  | .ex _ => false

def Projection (marks : List Bool) (ρ σ left right : Env S) :=
  ∀ i, if active marks i then ∃ j, ρ i = left j ∧ σ i = right j
       else ρ i = σ i

theorem Projection.onStep {marks : List Bool} {ρ σ left right : Env S}
    (h : Projection marks ρ σ left right) (x y : S) :
    Projection (true::marks) (push x ρ) (push y σ) (push x left) (push y right) := by
  intro i
  cases i with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ i =>
    have hi := h i
    change if active marks i then ∃ j, ρ i = push x left j ∧ σ i = push y right j else ρ i = σ i
    split at hi
    · next e =>
      rw [ite_eq_left e]
      obtain ⟨j,a,b⟩ := hi
      exact ⟨j+1,a,b⟩
    · next e => rwa [ite_eq_right e]

theorem Projection.offStep {marks : List Bool} {ρ σ left right : Env S}
    (h : Projection marks ρ σ left right) (x : S) :
    Projection (false::marks) (push x ρ) (push x σ) left right := by
  intro i
  cases i with
  | zero => exact Eq.refl x
  | succ i => exact h _

variable [Frame S]

def Match (marks : List Bool) (ρ σ : Env S) :=
  ∀ i j, active marks i = active marks j → Same (ρ i) (ρ j) (σ i) (σ j)

theorem build {marks : List Bool} {ρ σ left right : Env S}
    (h : Projection marks ρ σ left right) (rel : SameEnv left right) :
    Match marks ρ σ := by
  intro i j e
  have hi := h i
  have hj := h j
  rw [e] at hi
  cases b : active marks j with
  | false =>
    rw [b] at hi hj
    rw [show ρ i = σ i from hi,show ρ j = σ j from hj]
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩
  | true =>
    rw [b] at hi hj
    obtain ⟨u,iu,su⟩ := hi
    obtain ⟨v,jv,sv⟩ := hj
    rw [iu,su,jv,sv]
    exact rel _ _

theorem lift {marks bs use : List Bool} {ρ σ left right : Env S}
    (e : use.length = bs.length) (h : Projection marks ρ σ left right)
    (g : Game SameEnv (restrict bs use) left right) :
    Game (Match (use.reverse ++ marks)) bs ρ σ := by
  induction bs generalizing use marks ρ σ left right with
  | nil =>
    cases use with
    | nil => exact build h g
    | cons => simp at e
  | cons b bs ih =>
    cases use with
    | nil => simp at e
    | cons t ts =>
      have len := Nat.succ.inj e
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      cases t
      · cases b <;> exact fun x => ⟨x,ih len (h.offStep x) g⟩
      · cases b
        · intro y
          obtain ⟨x,hg⟩ := g y
          exact ⟨x,ih len (h.onStep x y) hg⟩
        · intro x
          obtain ⟨y,hg⟩ := g x
          exact ⟨y,ih len (h.onStep x y) hg⟩

theorem preserved {marks} {ρ σ : Env S} {p : Form}
    (h : Match marks ρ σ) (hp : SameSide marks p) : p.eval ρ ↔ p.eval σ := by
  induction p with
  | atom a =>
    have v := h a.l a.r (beq_iff_eq.mp hp)
    simp only [Form.eval,Atom.eval]
    split
    · exact v.1
    · exact v.2.1
  | neg p ih => exact not_congr (ih hp)
  | conj p t ip it =>
    rw [SameSide,Bool.and_eq_true] at hp
    exact and_congr (ip hp.1) (it hp.2)
  | ex => contradiction

variable [Images S]

theorem short (bs : List Bool) (e : bs.length ≤ 2) (n : Nat) :
    ∃ y : S, num (n+2) ≠ y ∧ Game SameEnv bs (fun _ => num (n+2)) (fun _ => y) := by
  have v : (∀ b ∈ bs, b = true) ∨ (∀ b ∈ bs, b = false) ∨
      bs = [true,false] ∨ bs = [false,true] := by
    match bs with
    | [] => simp
    | [a] => cases a <;> simp
    | [a,b] => cases a <;> cases b <;> simp
    | _::_::_::_ => simp at e
  rcases v with ha|ha|rfl|rfl
  · refine ⟨num (n+2+1),ne_of_mem (step _),?_⟩
    simpa only [Function.comp_def,bump_num] using game_up ha (fun _ => num (n+2) : Env S)
  · refine ⟨num (n+1),(ne_of_mem (step _)).symm,?_⟩
    simpa only [Function.comp_def,bump_num] using game_down ha (fun _ => num (n+1) : Env S)
  · exact ⟨num (n+1+2),ne_of_mem (step _),play_two _ _⟩
  · exact ⟨num (n+1+2),ne_of_mem (step _),play_two_dual _ _⟩

def testMask (p : Form) (use : List Bool) :=
  let m := p.front
  use.length == m.qs.length && (restrict m.qs use).length ≤ 2 && SameSide use.reverse m.body

theorem testMask_ok {p : Form} {use} (h : testMask p use) : Avoids (S := S) p.holds := by
  simp only [testMask,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  intro n u
  obtain ⟨y,ne,sg⟩ := short (S := S) _ h.1.2 n
  have proj : Projection [] (fun _ => num (n+2)) (fun _ => y) (fun _ => num (n+2)) (fun _ => y) :=
    fun _ => ⟨0,rfl,rfl⟩
  have big := lift h.1.1 proj sg
  rw [List.append_nil] at big
  have h1 := (p.front_ok.sem _).mp u.1
  have h2 := big.play (P := fun ρ => p.front.body.eval ρ) (Q := fun ρ => p.front.body.eval ρ)
    (fun _ _ rel => (preserved rel h.2).mp) h1
  exact ne (u.2 _ ((p.front_ok.sem _).mpr h2)).symm

def test (b : Block) :=
  (List.range 16).any fun m => testMask b.form ((List.range 4).map (fun i => m.testBit i))

theorem test_ok {b : Block} (h : test b) : Avoids (S := S) b.holds := by
  obtain ⟨_,_,h⟩ := List.any_eq_true.mp h
  rw [←b.form_holds]
  exact testMask_ok h

end Rayo.Edge.Support
