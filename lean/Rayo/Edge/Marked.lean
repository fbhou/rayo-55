import Rayo.Edge.Duplicate
import Rayo.Edge.Schedule

namespace Rayo.Edge
open Rayo55 Rayo55.Frame Rayo55.Boundary Rayo.Checker
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

def evalHF (ρ : Env Nat) : Form → Bool
  | .atom a => if a.eq then ρ a.l == ρ a.r else has (ρ a.r) (ρ a.l)
  | .conj p t => evalHF ρ p && evalHF ρ t
  | .neg p => !evalHF ρ p
  | .ex _ => false

theorem evalHF_iff (ρ : Env Nat) {p : Form} (hq : p.q = 0) :
    evalHF ρ p ↔ p.eval ((hf : Nat → S) ∘ ρ) := by
  induction p with
  | atom a =>
    cases h : a.eq
    · simp only [evalHF,Form.eval,Atom.eval,h,Bool.false_eq_true,ite_false,Function.comp_apply]
      exact hf_mem_iff.symm
    · simp only [evalHF,Form.eval,Atom.eval,h,ite_true,beq_iff_eq,Function.comp_apply]
      exact ⟨congrArg _,hf_inj⟩
  | conj p t ip it =>
    rw [Form.q] at hq
    simp only [evalHF,Form.eval,Bool.and_eq_true,ip (by omega),it (by omega)]
  | neg p ih => simp [evalHF,Form.eval,Bool.eq_false_iff,ih hq]
  | ex p ih => simp [Form.q] at hq

def triples : List (Nat × Nat × Nat) :=
  [(0,1,3),(0,3,1),(1,0,3),(1,3,0),(3,0,1),(3,1,0)]

def lastChoices : List Nat :=
  [0,1,3,11] ++ (List.range 16).map fun i =>
    4096 + (i%2) + 2*(i/2%2) + 8*(i/4%2) + 2048*(i/8%2)

def lastFails (body : Form) (a b c : Nat) :=
  lastChoices.any fun d => !(evalHF (push d (push c (push b (push a (fun _ => 11))))) body)

def marked (b : Block) : Bool :=
  let m := b.form.front
  m.qs == [true,true,true,false] && triples.all (fun (a,b,c) => lastFails m.body a b c)

theorem mapped_push (i : Nat) (f : Env Nat) :
    (hf : Nat → S) ∘ push i f = push (hf i) (hf ∘ f) := by
  funext j
  cases j <;> rfl

theorem lastFails_ok {body : Form} {a b c} (hq : body.q = 0) (h : lastFails body a b c) :
    ¬(∀ d : S, body.eval (push d (push (hf c) (push (hf b) (push (hf a) (fun _ => num 3)))))) := by
  intro v
  obtain ⟨d,_,e⟩ := List.any_eq_true.mp h
  rw [Bool.not_eq_true',Bool.eq_false_iff] at e
  apply e
  apply (evalHF_iff (S := S) _ hq).mpr
  simp only [mapped_push]
  simp only [Function.comp_def,hf_eleven]
  exact v _

def Exhaust (x a b c : S) := ∀ z, z ∈ᵥ x → z = a ∨ z = b ∨ z = c

theorem marked_three {n : Nat} {a b c : S} (h : Exhaust (num (n+3)) a b c) :
    n = 0 ∧ ∃ t ∈ triples, a = hf t.1 ∧ b = hf t.2.1 ∧ c = hf t.2.2 := by
  have e0 := h _ (mem0 (n+2))
  have e1 := h _ (mem1 (n+1))
  have e2 := h _ (Boundary.two n)
  have d01 : (zero : S) ≠ sing zero := apart _
  have d02 : (zero : S) ≠ num 2 := (nz 0).symm
  have d12 : (sing (zero : S)) ≠ num 2 := (not_single 0 _).symm
  constructor
  · cases n with
    | zero => rfl
    | succ n =>
      have e3 := h (num 3) (num_mem_iff.mpr (by omega))
      have d03 : (zero : S) ≠ num 3 := (nz 1).symm
      have d13 : (sing (zero : S)) ≠ num 3 := (not_single 1 _).symm
      have d23 : (num 2 : S) ≠ num 3 := ne_of_mem (step _)
      grind
  · simp only [triples,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
      exists_eq_left,hf_zero,hf_one,hf_three]
    grind

variable [Images S] [Unions S]

theorem marked_ok {p : Block} (hm : marked p) : Larger (S := S) p.holds := by
  simp only [marked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hm
  intro n hu
  let x : S := num (n+3)
  let f := p.form.front.body
  have hq : f.q = 0 := p.form.front_ok.spec.2.1
  have H (y : S) : p.holds y ↔ ∃ a b c, ∀ d, f.eval (push d (push c (push b (push a (fun _ => y))))) := by
    have h := p.form.front_ok.sem (fun _ => y)
    rw [hm.1] at h
    exact (p.form_eval _).symm.trans h
  obtain ⟨a,b,c,h⟩ := (H x).mp hu.1
  by_cases e : Exhaust x a b c
  · obtain ⟨rfl,t,ht,rfl,rfl,rfl⟩ := marked_three (n := n) e
    rcases t with ⟨i,j,k⟩
    exact lastFails_ok hq (hm.2 _ ht) h
  unfold Exhaust at e
  obtain ⟨t,ht⟩ := Classical.not_forall.mp e
  have tx : t ∈ᵥ x := Classical.byContradiction fun k => ht fun z => (k z).elim
  have nt : ¬(t = a ∨ t = b ∨ t = c) := fun z => ht (fun _ => z)
  let ρ := push c (push b (push a (fun _ => x)))
  let D := hull (range ρ)
  have inD (i) : ρ i ∈ᵥ D := hull_in ((range_iff _ _).mpr ⟨i,rfl⟩)
  have xd : x ∈ᵥ D := inD 3
  have tr := hull_trans (range ρ)
  have ne : ∀ i, ρ i ≠ t := by
    intro i
    match i with
    | 0 => exact fun e => nt (.inr (.inr e.symm))
    | 1 => exact fun e => nt (.inr (.inl e.symm))
    | 2 => exact fun e => nt (.inl e.symm)
    | _+3 => exact (ne_of_mem tx).symm
  let g := duplicate D t
  have move := copy_response ρ tr inD (tr tx xd) ne
  have hg : p.holds (g x) := by
    apply (H _).mpr
    refine ⟨g a,g b,g c,?_⟩
    intro d
    obtain ⟨z,hz⟩ := move d
    have E : g ∘ ρ = push (g c) (push (g b) (push (g a) (fun _ => g x))) := by
      funext i
      match i with
      | 0 | 1 | 2 | _+3 => rfl
    have result : f.eval (push d (g ∘ ρ)) := (Form.qfree hq hz).mp (h z)
    rwa [E] at result
  exact changes xd tx (hu.2 _ hg)

end Rayo.Edge
