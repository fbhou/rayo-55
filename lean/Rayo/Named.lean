import Rayo.Enumerate

/-! Ordinary variable names with shadowing. There is no bound on the supply
of names. A name is one token regardless of its index. -/
namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]

inductive Token where
  | var (i : Nat)
  | lb | rb | eq | mem | neg | conj | ex
  deriving DecidableEq, Repr

inductive Expr where
  | atom (l r : Nat) (eq : Bool)
  | neg (p : Expr)
  | conj (p t : Expr)
  | ex (i : Nat) (p : Expr)
  deriving DecidableEq, Repr

namespace Expr

def tokens : Expr → List Token
  | .atom l r e => [.var l,if e then .eq else .mem,.var r]
  | .neg p => [.lb,.neg] ++ p.tokens ++ [.rb]
  | .conj p t => [.lb] ++ p.tokens ++ [.conj] ++ t.tokens ++ [.rb]
  | .ex i p => [.ex,.var i,.lb] ++ p.tokens ++ [.rb]

def within (l : List Nat) : Expr → Prop
  | .atom i j _ => i ∈ l ∧ j ∈ l
  | .neg p => p.within l
  | .conj p t => p.within l ∧ t.within l
  | .ex i p => p.within (i::l)

def eval (ρ : Env S) : Expr → Prop
  | .atom i j e => if e then ρ i = ρ j else mem (ρ i) (ρ j)
  | .neg p => ¬p.eval ρ
  | .conj p t => p.eval ρ ∧ t.eval ρ
  | .ex i p => ∃ x, p.eval (fun j => if i = j then x else ρ j)

def holds (p : Expr) (x : S) := p.eval (fun _ => x)

def compile (l : List Nat) : Expr → Form
  | .atom i j e => .atom ⟨l.idxOf i,l.idxOf j,e⟩
  | .neg p => .neg (p.compile l)
  | .conj p t => .conj (p.compile l) (t.compile l)
  | .ex i p => .ex (p.compile (i::l))

theorem compile_len (p : Expr) (l : List Nat) : (p.compile l).len = p.tokens.length := by
  induction p generalizing l <;> simp only [tokens,compile,Form.len,List.length_append,
    List.length_cons,List.length_nil, *] <;> omega

theorem compile_scope {p : Expr} {l} : (p.compile l).within l.length ↔ p.within l := by
  induction p generalizing l with
  | atom i j e => simp [compile,Form.within,Atom.within,within,List.idxOf_lt_length_iff]
  | neg p ih => exact ih
  | conj p t ip it => exact and_congr ip it
  | ex i p ih => exact ih (l := i::l)

theorem compile_eval {p : Expr} {l : List Nat} {ρ σ : Env S} (s : p.within l)
    (e : ∀ i ∈ l, ρ i = σ (l.idxOf i)) : (p.compile l).eval σ ↔ p.eval ρ := by
  induction p generalizing l ρ σ with
  | atom i j eq =>
    rw [within] at s
    simp [compile,Form.eval,Atom.eval,eval,e i s.1,e j s.2]
  | neg p ih => exact not_congr (ih s e)
  | conj p t ip it => exact and_congr (ip s.1 e) (it s.2 e)
  | ex i p ih =>
    apply exists_congr
    intro x
    apply ih (l := i::l) s
    intro j hj
    by_cases ij : i = j
    · simp [ij]
    · have h := (List.mem_cons.mp hj).resolve_left (Ne.symm ij)
      simp [ij,List.idxOf_cons,e j h]

theorem compile_holds {p : Expr} {i} (s : p.within [i]) :
    (p.compile [i]).holds = (p.holds : S → Prop) :=
  funext fun _ => propext (compile_eval s fun _ _ => rfl)

def free (i : Nat) : Expr → Prop
  | .atom a b _ => i = a ∨ i = b
  | .neg p => p.free i
  | .conj p t => p.free i ∨ t.free i
  | .ex j p => j ≠ i ∧ p.free i

theorem free_mem {p : Expr} {i : Nat} {l : List Nat}
    (s : p.within l) (h : p.free i) : i ∈ l := by
  induction p generalizing l with
  | atom a b e => exact h.elim (fun e => e.symm ▸ s.1) (fun e => e.symm ▸ s.2)
  | neg p ih => exact ih s h
  | conj p t ip it => exact h.elim (ip s.1) (it s.2)
  | ex j p ih => exact (List.mem_cons.mp (ih (l := j::l) s h.2)).resolve_left (Ne.symm h.1)

theorem free_congr (p : Expr) {ρ σ : Env S} (h : ∀ i, p.free i → ρ i = σ i) :
    p.eval ρ ↔ p.eval σ := by
  induction p generalizing ρ σ with
  | atom a b e =>
    rw [eval,eval,h a (.inl rfl),h b (.inr rfl)]
  | neg p ih => exact not_congr (ih h)
  | conj p t ip it => exact and_congr (ip fun i hi => h i (.inl hi)) (it fun i hi => h i (.inr hi))
  | ex j p ih =>
    apply exists_congr
    intro a
    apply ih
    intro i hi
    by_cases e : j = i
    · simp [e]
    · simp [e,h i ⟨e,hi⟩]

theorem unique_free {p : Expr} {j : Nat} {x : S} (s : p.within [j]) (u : UniqueAt p.holds x) :
    ∀ i, p.free i ↔ i = j := by
  intro i
  refine ⟨fun h => List.mem_singleton.mp (free_mem s h),?_⟩
  rintro rfl
  apply Classical.byContradiction
  intro h
  have t : p.holds (succ x) := (p.free_congr (ρ := fun _ => x) (σ := fun _ => succ x)
    fun k hk => (h (List.mem_singleton.mp (free_mem s hk) ▸ hk)).elim).mp u.1
  have m := step x
  rw [u.2 _ t] at m
  exact ir _ m

end Expr

def labels : Nat → List Nat
  | 0 => []
  | n+1 => n :: labels n

@[simp] theorem labels_length (n) : (labels n).length = n := by
  induction n <;> simp [labels, *]

theorem index_label {i n : Nat} (h : i < n) : (labels n).idxOf (n-1-i) = i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [labels]
    | succ i =>
      have ne : n ≠ n+1-1-(i+1) := by omega
      rw [labels,List.idxOf_cons,ite_eq_right (by simpa using ne)]
      rw [show n+1-1-(i+1) = n-1-i by omega,ih (by omega)]

def Form.named (n : Nat) : Form → Expr
  | .atom a => .atom (n-1-a.l) (n-1-a.r) a.eq
  | .neg p => .neg (p.named n)
  | .conj p t => .conj (p.named n) (t.named n)
  | .ex p => .ex n (p.named (n+1))

theorem Form.roundtrip {n : Nat} {p : Form} (h : p.within n) :
    (p.named n).compile (labels n) = p := by
  induction p generalizing n with
  | atom a =>
    simp only [named,Expr.compile,index_label h.1,index_label h.2]
  | neg p ih => exact congrArg Form.neg (ih h)
  | conj p t ip it => rw [named,Expr.compile,ip h.1,it h.2]
  | ex p ih => exact congrArg Form.ex (ih (n := n+1) h)

def RawNamed (S : Type u) [Frame S] (budget m : Nat) : Prop :=
  ∃ (i : Nat) (p : Expr), p.within [i] ∧ p.tokens.length ≤ budget ∧ UniqueAt p.holds (num m : S)

theorem names_iff (S : Type u) [Frame S] (budget m : Nat) :
    RawNamed S budget m ↔ Named S budget m := by
  constructor
  · rintro ⟨i,p,h,le,hu⟩
    exact ⟨p.compile [i],Expr.compile_scope.mpr h,(p.compile_len _).symm ▸ le,
      by rw [Expr.compile_holds h];exact hu⟩
  · rintro ⟨p,h,le,hu⟩
    have e : (p.named 1).compile [0] = p := Form.roundtrip h
    have s : (p.named 1).within [0] := Expr.compile_scope.mp (by rw [e]; exact h)
    refine ⟨0,p.named 1,s,?_,?_⟩
    · rw [←Expr.compile_len _ [0],e];exact le
    · rw [←Expr.compile_holds s,e];exact hu

def OnlyX (S : Type u) [Frame S] (budget m : Nat) :=
  ∃ p : Expr, p.within [0] ∧ (∀ i, p.free i ↔ i = 0) ∧
    p.tokens.length ≤ budget ∧ UniqueAt p.holds (num m : S)

theorem onlyX_iff (S : Type u) [Frame S] (budget m : Nat) :
    OnlyX S budget m ↔ Named S budget m := by
  constructor
  · rintro ⟨p,s,_,l,u⟩
    exact (names_iff _ _ _).mp ⟨0,p,s,l,u⟩
  · rintro ⟨p,h,le,hu⟩
    have e : (p.named 1).compile [0] = p := Form.roundtrip h
    have s : (p.named 1).within [0] := Expr.compile_scope.mp (by rw [e]; exact h)
    have u : UniqueAt (p.named 1).holds (num m : S) := by
      rw [←Expr.compile_holds s,e];exact hu
    exact ⟨_,s,Expr.unique_free s u,by rw [←Expr.compile_len _ [0],e];exact le,u⟩

/-- Rendering for the three names used by the upper-bound expression. -/
def renderSmall : Token → Char
  | .lb => '(' | .rb => ')' | .eq => '=' | .mem => '∈'
  | .neg => '¬' | .conj => '∧' | .ex => '∃'
  | .var 0 => 'x' | .var 1 => 'a' | .var 2 => 'b' | .var _ => '?'

def upperString := String.ofList ((Form.two.named 1).tokens.map renderSmall)
theorem literal_equal :
    upperString = "(¬∃a((¬(∃b((b∈x∧(¬a=b)))∧(¬(∃b(b∈a)∧∃b((b∈x∧a∈b))))))))" := by
  rfl

#guard upperString == (include_str "../../results/Rayo-optimality/upper55.txt").trimAscii.toString
theorem literal_length : upperString.length = 55 := by
  rw [upperString,String.length_ofList,List.length_map,←Expr.compile_len _ [0]]
  rfl

end Rayo
