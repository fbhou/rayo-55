import Rayo.Edge.Vectors
import Rayo.Filters

namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]

def Matrix.holds (m : Matrix) (x : S) := run m.qs (fun σ => m.body.eval σ) (fun _ => x)

theorem Form.matrix_iff (p : Form) (x : S) : p.holds x ↔ p.front.holds x :=
  p.front_ok.sem _

theorem Block.matrix_iff (p : Block) (x : S) : p.holds x ↔ p.form.front.holds x :=
  (p.form_eval _).symm.trans (p.form.matrix_iff x)

namespace Edge
open Rayo.Diagram

omit [Frame S] in
theorem commute (p : Bool) (R : S → S → Prop) :
    quantify p (fun x => quantify p (fun y => R y x)) ↔
      quantify p (fun x => quantify p (fun y => R x y)) := by
  cases p
  · exact ⟨fun f x y => f y x,fun f x y => f y x⟩
  · exact ⟨fun ⟨x,y,h⟩ => ⟨y,x,h⟩,fun ⟨x,y,h⟩ => ⟨y,x,h⟩⟩

def switch : Nat → List Bool → Nat → Nat
  | 0, p::q::ps => if p == q then lifts ps.length (Block.swap 0 1) else id
  | n+1, _::ps => switch n ps
  | _, _ => id

omit [Frame S] in
theorem switch_run (i : Nat) (p : List Bool) (P : Env S → Prop) (ρ : Env S) :
    run p (fun σ => P (σ ∘ switch i p)) ρ ↔ run p P ρ := by
  induction i generalizing p ρ with
  | zero =>
    match p with
    | [] => exact Iff.rfl
    | [_] => exact Iff.rfl
    | a::b::ps =>
      by_cases e : a = b
      · subst b
        simp only [switch,BEq.rfl,ite_true,run]
        refine Iff.trans ?_ (commute a (fun x y => run ps P (push y (push x ρ))))
        apply quant_congr
        intro x
        apply quant_congr
        intro y
        rw [run_lifts]
        have z : push y (push x ρ) ∘ Block.swap 0 1 = push x (push y ρ) := by
          funext j
          match j with
          | 0 | 1 => rfl
          | j+2 => simp [Block.swap]
        rw [z]
      · simp only [switch,beq_iff_eq,e,ite_false,Function.comp_id]
  | succ i ih =>
    cases p with
    | nil => exact Iff.rfl
    | cons p ps => exact quant_congr fun x => ih ps (push x ρ)

def rearrange (m : Matrix) : List Nat → Matrix
  | [] => m
  | i::is => rearrange ⟨m.qs,m.body.rename (switch i m.qs)⟩ is

theorem rearrange_iff (m : Matrix) (is : List Nat) (x : S) :
    (rearrange m is).holds x ↔ m.holds x := by
  induction is generalizing m with
  | nil => exact Iff.rfl
  | cons i is ih =>
    rw [rearrange,ih]
    simp only [Matrix.holds,Form.eval_rename]
    exact switch_run i m.qs (fun σ => m.body.eval σ) _

theorem rearrange_q (m : Matrix) (is : List Nat) :
    (rearrange m is).body.q = m.body.q := by
  induction is generalizing m with
  | nil => rfl
  | cons i is ih => rw [rearrange,ih];exact Form.q_rename _ _

/-- Insert a redundant quantifier at any point. An inserted existential
may be required to equal a particular parameter already in scope. -/
def condition (outer : Nat) (universal : Bool) (g : Nat) : Form :=
  if universal || g == 0 then .atom ⟨0,0,true⟩
  else .atom ⟨0,outer+1-g+1,true⟩

def inflate (m : Matrix) (i : Nat) (universal : Bool) (g : Nat) : Matrix :=
  let suffix := m.qs.drop i
  let renamed := m.body.rename (lifts suffix.length Nat.succ)
  let f := Form.join 0 suffix.length (condition i universal g) renamed
  ⟨m.qs.take i ++ (!universal)::suffix, f⟩

omit [Frame S] in
theorem run_congr (bs : List Bool) {P Q : Env S → Prop} (h : ∀ σ, P σ ↔ Q σ) (ρ : Env S) :
    run bs P ρ ↔ run bs Q ρ := by
  rw [show P = Q from funext fun σ => propext (h σ)]

theorem insert_iff (f : Form) (bs : List Bool) (i : Nat) (u : Bool) (g : Nat)
    (ρ : Env S) :
    run ((!u)::bs) (fun σ => (Form.join 0 bs.length (condition i u g)
      (f.rename (lifts bs.length Nat.succ))).eval σ) ρ ↔
      run bs (fun σ => f.eval σ) ρ := by
  have step (y : S) : run bs (fun σ => (Form.join 0 bs.length (condition i u g)
      (f.rename (lifts bs.length Nat.succ))).eval σ) (push y ρ) ↔
      (condition i u g).eval (push y ρ) ∧ run bs (fun σ => f.eval σ) ρ := by
    refine (Form.join_eval [] bs _ _ _).trans (and_congr Iff.rfl ?_)
    simp only [Form.eval_rename]
    exact run_lifts bs Nat.succ (fun σ => f.eval σ) (push y ρ)
  rw [run]
  apply Iff.trans (quant_congr (b := !u) step)
  cases u
  · refine ⟨fun ⟨_,_,v⟩ => v,fun v => ⟨ρ (i+1-g),?_,v⟩⟩
    unfold condition
    split <;> rfl
  · exact ⟨fun h => (h zero).2,fun h _ => ⟨rfl,h⟩⟩

theorem inflate_iff (m : Matrix) (i : Nat) (u : Bool) (g : Nat) (x : S) :
    (inflate m i u g).holds x ↔ m.holds x := by
  unfold Matrix.holds
  simp only [inflate]
  rw [run_append]
  have e := run_append (m.qs.take i) (m.qs.drop i) (fun σ => m.body.eval σ) (fun _ => x)
  rw [List.take_append_drop] at e
  exact (run_congr _ (insert_iff m.body (m.qs.drop i) i u g) _).trans e.symm

theorem inflate_q (m : Matrix) (i : Nat) (u : Bool) (g : Nat) :
    (inflate m i u g).body.q = m.body.q := by
  simp only [inflate,Form.join,Form.q,Form.q_rename]
  unfold condition
  split <;> simp [Form.q]

def arrange (m : Matrix) (ids : List Nat) :=
  match ids with
  | 9::i::u::g::is => inflate (rearrange m is) i (u != 0) g
  | is => rearrange m is

theorem arrange_iff (m : Matrix) (ids : List Nat) (x : S) : (arrange m ids).holds x ↔ m.holds x := by
  unfold arrange
  split
  · exact (inflate_iff _ _ _ _ _).trans (rearrange_iff _ _ _)
  · exact rearrange_iff _ _ _

theorem arrange_q (m : Matrix) (ids : List Nat) : (arrange m ids).body.q = m.body.q := by
  unfold arrange
  split
  · exact (inflate_q _ _ _ _).trans (rearrange_q _ _)
  · exact rearrange_q _ _

def direct (p : Bool) (b : Block) (ids : List Nat) := arrange (oriented p b).front ids

theorem direct_ok (p : Bool) (b : Block) (ids : List Nat) (x : S) :
    (direct p b ids).holds x ↔ (if p then b.holds x else ¬b.holds x) :=
  (arrange_iff _ _ _).trans (((oriented p b).matrix_iff _).symm.trans (oriented_iff _ _ _))

theorem direct_q (p : Bool) (b : Block) (ids : List Nat) : (direct p b ids).body.q = 0 :=
  (arrange_q _ _).trans ((oriented p b).front_ok.spec.2.1)

def compare (a b : Block) (d : Domain) (p q : Bool) (ids : List Nat) :=
  Five.implies d (direct p a ids) (direct q b [])

theorem compare_ok {a b : Block} {d : Domain} {p q ids} (c : compare a b d p q ids)
    {x : S} (h : d.holds x) (k : if p then a.holds x else ¬a.holds x) :
    if q then b.holds x else ¬b.holds x :=
  (direct_ok q b [] x).mp (Five.transfer c (direct_q _ _ _) (direct_q _ _ _) h
    ((direct_ok _ _ _ _).mpr k))

end Edge
end Rayo
