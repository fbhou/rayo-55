import Rayo.Checker.Batch

namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]

/-- No equality test on source strings is relied upon. A successful
comparison below implies equality of the complete formal syntax. -/
def sameTree : Nat → Block → Block → Bool
  | 0,_,_ => false
  | k+1,.mk a as cs,.mk b bs ds =>
      a == b && decide (as = bs) && cs.isEqv ds (sameTree k)

theorem eqv_implies_eq {α : Type} {f : α → α → Bool} (h : ∀ a b, f a b → a = b) :
    ∀ (l r : List α), l.isEqv r f → l = r := by
  intro l
  induction l with
  | nil =>
    rintro (_|⟨b,r⟩) e
    · rfl
    · contradiction
  | cons a l ih =>
    rintro (_|⟨b,r⟩) e
    · contradiction
    · rw [List.isEqv_cons_cons,Bool.and_eq_true] at e
      rw [h a b e.1,ih r e.2]

theorem sameTree_ok (k : Nat) (a b : Block) (e : sameTree k a b) : a = b := by
  induction k generalizing a b with
  | zero => contradiction
  | succ k ih =>
    cases a
    cases b
    simp only [sameTree,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
    rw [e.1.1,e.1.2,eqv_implies_eq ih _ _ e.2]

namespace Tape

/-- Arbitrary encoded blocks, independently matched with the current
enumerator output by sameTree. A malformed record has no special status. -/
def blockAt (t : ByteArray) : Nat → Nat → Block × Nat
  | 0, p => (.mk 0 [] [],p)
  | fuel+1, p =>
    let k := byte t p
    let len := byte t (p+1)
    let many := byte t (p+2)
    let as := (List.range len).map fun i =>
      let j := p+3+3*i
      Atom.mk (byte t j) (byte t (j+1)) (byte t (j+2) == 1)
    let (ds,q) := loop (fun (l,j) _ =>
      let (c,r) := blockAt t fuel j
      (c::l,r)) many ([],p+3+3*len)
    (.mk k as ds.reverse,q)

def blocks (s : String) : Array Block :=
  ((s.splitOn "\n").filterMap fun line =>
    if line.isEmpty then none else some (blockAt line.toUTF8 16 0).1).toArray

def lookup (bs : Array Block) (t : ByteArray) (b : Block) (p : Nat) : Option Nat :=
  let (i,q) := word t p
  match bs[i]? with
  | none => none
  | some a => if sameTree 16 a b then some q else none

def AllAvoid (S : Type u) [Frame S] (bs : Array Block) :=
  ∀ b ∈ bs, Avoids (S := S) b.holds

theorem lookup_ok {bs} (h : AllAvoid S bs) : Correct S (lookup bs) := by
  intro t b p q e
  unfold lookup at e
  split at e
  next i j he =>
    split at e
    · contradiction
    · next a ha =>
      split at e
      · next hs =>
        rw [←sameTree_ok _ _ _ hs]
        exact h a (Array.mem_of_getElem? ha)
      · contradiction

def test (v : Header) (i : Nat) (gaps : Array Block) (s : String) :=
  batchCheck (lookup gaps) (batch v i) s.toUTF8

theorem test_ok [Images S] [Unions S] {v i gaps t} (h : AllAvoid S gaps) (p : test v i gaps t) :
    Rules.Tested S rules (batch v i) := batch_ok (lookup_ok h) p

end Tape
end Rayo.Checker
