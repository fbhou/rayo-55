import Rayo.Edge.Five

/-! One bit per diagram. The bit position proof works for any list of
charts, in arbitrary order, even with repetitions. -/
namespace Rayo.Edge.Five
open Rayo55 Rayo55.Frame Rayo.Checker Rayo.Diagram
universe u
variable {S : Type u} [Frame S]

def pos : Nat → Point
  | 0 => none
  | i+1 => some (place i)

def trim (a : Atom) : Atom := ⟨min 4 a.l,min 4 a.r,a.eq⟩

theorem trim_in (a : Atom) : trim a ∈ atoms 5 := by
  rw [mem_atoms]
  simp only [Atom.within,trim]
  omega

theorem pos_trim (i) : pos (min 4 i) = pos i := by
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | i+4 => rw [Nat.min_eq_left (by omega)];rfl

def truth (a : Atom) (z : Chart) :=
  z.edge (pos a.l) (pos a.r) == (if a.eq then Link.same else Link.inside)

theorem trim_eq (a : Atom) : truth (trim a) = truth a := by
  funext z
  simp [truth,trim,pos_trim]
  rfl

def putBit (p : Chart → Bool) (m : Nat) (z : Chart) :=
  m <<< 1 ||| (p z).toNat

def column (cs : List Chart) (p : Chart → Bool) := cs.foldl (putBit p) 0

theorem put_shift (p : Chart → Bool) (m i : Nat) (z : Chart) :
    has (putBit p m z) (i+1) = has m i := by
  have e : (p z).toNat < 2^(i+1) := by
    have t := Nat.lt_two_pow_self (n := i+1)
    cases p z <;> simp <;> omega
  simp [putBit,has,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow e]

theorem put_head (p : Chart → Bool) (m : Nat) (z : Chart) :
    has (putBit p m z) 0 = p z := by
  cases e : p z <;> simp [has,putBit,e] <;> rfl

theorem col_shift (p : Chart → Bool) (cs : List Chart) (m i : Nat) :
    has (cs.foldl (putBit p) m) (i+cs.length) = has m i := by
  induction cs generalizing m i with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,List.length_cons,show i+(cs.length+1)=i+1+cs.length by omega,ih,put_shift]

theorem col_index {z : Chart} {cs : List Chart} (h : z ∈ cs) :
    ∃ i, ∀ p, has (column cs p) i = p z := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  refine ⟨0+r.length,fun p => ?_⟩
  rw [column,List.foldl_append,List.foldl_cons,col_shift,put_head]

structure Vectors where
  full : Nat
  cols : List (Atom × Nat)

def build (cs : List Chart) : Vectors :=
  ⟨column cs (fun _ => true),(atoms 5).map fun a => (a,column cs (truth a))⟩

@[noinline] def emptyCols := build (rows .zero)
@[noinline] def ordCols := build (rows .ordinal)
@[noinline] def allCols := build (rows .unrestricted)

/-- All uses of a given domain share its primitive columns. -/
def table : Domain → Vectors
  | .zero => emptyCols
  | .ordinal => ordCols
  | .unrestricted => allCols

theorem table_eq (d : Domain) : table d = build (rows d) := by cases d <;> rfl

def findCol (a : Atom) : List (Atom × Nat) → Nat
  | [] => 0
  | (b,m)::rest => if a = b then m else findCol a rest

theorem findCol_ok (a : Atom) {as : List Atom} (h : a ∈ as) (f : Atom → Nat) :
    findCol a (as.map fun x => (x,f x)) = f a := by
  induction as with
  | nil => simp at h
  | cons b as ih =>
    rw [List.map_cons,findCol]
    split
    · next e => rw [e]
    · next e => exact ih ((List.mem_cons.mp h).resolve_left e)

def bits (v : Vectors) : Form → Nat
  | .atom a => findCol (trim a) v.cols
  | .neg p => v.full ^^^ bits v p
  | .conj p q => bits v p &&& bits v q
  | .ex _ => 0

theorem bit_eval {v : Pt → S} {x : S} {d : Domain} {i : Nat} {ρ : Env S}
    (align : ∀ j, ptsAt v x (pos j) = ρ j)
    (index : ∀ p, has (column (rows d) p) i = p (actual v x))
    {f : Form} (hf : f.q = 0) : has (bits (table d) f) i ↔ f.eval ρ := by
  induction f with
  | atom a =>
    rw [bits,table_eq]
    change has (findCol (trim a) ((atoms 5).map (fun a => (a,column (rows d) (truth a))))) i ↔ _
    rw [findCol_ok (trim a) (trim_in a) (fun a => column (rows d) (truth a)),trim_eq,index]
    cases e : a.eq <;> simp [truth,e,edge_actual,align,Form.eval,Atom.eval]
  | neg p ih =>
    have h : (table d).full.testBit i = true := by
      rw [table_eq]
      exact index (fun _ => true)
    rw [bits,Form.eval,←ih hf]
    simp [has,Nat.testBit_xor,h]
  | conj p q ip iq =>
    rw [Form.q] at hf
    rw [bits,bit_and,Form.eval,ip (by omega),iq (by omega)]
  | ex _ _ => simp [Form.q] at hf

def implies (d : Domain) (a b : Matrix) :=
  a.qs.length == 4 && a.qs == b.qs &&
    subset (bits (table d) a.body) (bits (table d) b.body)

theorem transfer {d : Domain} {a b : Matrix} {x : S} (h : implies d a b)
    (qa : a.body.q = 0) (qb : b.body.q = 0) (hx : d.holds x) :
    run a.qs (fun σ => a.body.eval σ) (fun _ => x) →
    run b.qs (fun σ => b.body.eval σ) (fun _ => x) := by
  simp only [implies,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨len,seq⟩,sub⟩ := h
  rw [←seq]
  generalize he : a.qs = qs
  rw [he] at len
  match qs with
  | [u,v,r,s] =>
    apply quant_mono u
    intro α
    apply quant_mono v
    intro β
    apply quant_mono r
    intro γ
    apply quant_mono s
    intro δ
    let ρ := push δ (push γ (push β (push α (fun _ => x))))
    let named : Pt → S := fun i => ρ (4-i.val)
    have alignment : ∀ j, ptsAt named δ (pos j) = ρ j := by
      intro j
      match j with
      | 0 | 1 | 2 | 3 | _+4 => rfl
    obtain ⟨i,hi⟩ := col_index (occurs5 named δ hx)
    exact fun hp => (bit_eval alignment hi qb).mp
      (subset_iff.mp sub i ((bit_eval alignment hi qa).mpr hp))
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len

end Rayo.Edge.Five
