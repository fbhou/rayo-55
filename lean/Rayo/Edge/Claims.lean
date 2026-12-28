import Rayo.Edge.Reference
import Rayo.Checker.References

namespace Rayo.Edge
open Rayo55 Rayo55.Frame Rayo55.Boundary Rayo.Checker
universe u
variable {S : Type u} [Frame S]

/-- The assertion used as the source of a matrix comparison. -/
inductive Claim where
  | falseOnOrdinals | trueOnOrdinals | atZero | atOne | atTwo | other
  deriving DecidableEq, Repr

structure Example where
  mark : Claim
  b : Block

namespace Example
def Valid (S : Type u) [Frame S] (e : Example) :=
  match e.mark with
  | .falseOnOrdinals => ∀ n : Nat, ¬e.b.holds (num (n+3) : S)
  | .trueOnOrdinals => ∀ n : Nat, e.b.holds (num (n+3) : S)
  | .atZero => e.b.holds (zero : S)
  | .atOne => e.b.holds (sing zero : S)
  | .atTwo => e.b.holds (num 2 : S)
  | .other => ∃ x : S, (∀ n, x ≠ num (n+3)) ∧ e.b.holds x

def test (e : Example) (b : Block) (ids : List Nat) :=
  match e.mark with
  | .falseOnOrdinals => compare e.b b .ordinal false false ids || compare e.b b .ordinal false true ids
  | .trueOnOrdinals => compare e.b b .ordinal true true ids
  | .atZero => compare e.b b .zero true true ids
  | .atOne | .atTwo => compare e.b b .ordinal true true ids
  | .other => compare e.b b .unrestricted true true ids

theorem test_ok {e : Example} {b ids} (h : Valid S e) (t : test e b ids) :
    Larger (S := S) b.holds := by
  rcases e with ⟨k,a⟩
  cases k <;> simp only [Valid,test] at h t
  · rw [Bool.or_eq_true] at t
    exact t.elim (fun v => via_ord v h) (fun v => via_ord v h)
  · exact via_ord t h
  · have hb : b.holds (zero : S) := compare_ok t rfl h
    exact fun n hn => nz (n+1) (hn.2 _ hb).symm
  · have hb : b.holds (sing zero : S) :=
      compare_ok t (x := (sing zero : S)) ⟨1,rfl⟩ h
    exact fun n hn => not_single (n+1) _ (hn.2 _ hb).symm
  · have hb : b.holds (num 2 : S) :=
      compare_ok t (x := (num 2 : S)) ⟨2,rfl⟩ h
    exact Boundary.low hb
  · obtain ⟨x,ne,ha⟩ := h
    have hb : b.holds x := compare_ok t trivial ha
    exact fun n hn => ne n (hn.2 _ hb)

def ofRef (r : Ref) : Example :=
  let tag := match r.claim with
    | .fails => Claim.falseOnOrdinals
    | .emptySet => .atZero
    | .unit => .atOne
    | .pairless | .hole => .other
  ⟨tag,r.b⟩

theorem ofRef_ok {r} (h : Ref.Valid S r) : Valid S (ofRef r) := by
  rcases r with ⟨k,b⟩
  cases k with
  | fails => exact fun n => h (n+1)
  | emptySet | unit => exact h
  | pairless =>
    exact ⟨_,fun n => Ref.Claim_not_target .pairless (n+1),h⟩
  | hole =>
    exact ⟨_,fun n => Ref.Claim_not_target .hole (n+1),h⟩

end Example

def Certified (S : Type u) [Frame S] (es : List Example) :=
  ∀ e ∈ es, Example.Valid S e

theorem combine_families {es} {rs : List Ref} (h : Certified S es) (h' : ∀ r ∈ rs, Ref.Valid S r) :
    Certified S (es ++ rs.map Example.ofRef) := by
  intro e he
  rcases List.mem_append.mp he with hv|hv
  · exact h _ hv
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    exact Example.ofRef_ok (h' _ hr)

def reference (es : Array Example) (t : ByteArray) (p : Nat) (b : Block) :=
  let ij := Tape.word t p
  match es[ij.1]? with
  | some e => e.test b (Tape.names t ij.2).1
  | none => false

theorem reference_ok {es t p b} (h : Certified S es) (hg : reference es.toArray t p b) :
    Larger (S := S) b.holds := by
  unfold reference at hg
  dsimp only at hg
  split at hg
  · next e he =>
    exact Example.test_ok (h e (by simpa using Array.mem_of_getElem? he)) hg
  · contradiction

def solveOne (ms : Array Matrix) (es : Array Example) (s : String) (b : Block) : Bool :=
  let t := s.toUTF8
  let k := Tape.byte t 0
  if k == 0 then general b
  else if k == 1 then readProof t b 1 == some t.size
  else if k == 2 then proxy t b 1 == some t.size
  else if k == 3 then fromStandard ms t 1 b
  else reference es t 1 b

variable [Images S] [Unions S]

theorem solveOne_ok {ms es s b} (m : Standards S ms) (h : Certified S es)
    (e : solveOne ms.toArray es.toArray s b) : Larger (S := S) b.holds := by
  unfold solveOne at e
  dsimp only at e
  split at e
  · exact general_ok e
  split at e
  · exact readProof_ok _ _ _ _ (beq_iff_eq.mp e)
  split at e
  · exact proxy_ok _ _ _ _ (beq_iff_eq.mp e)
  split at e
  · exact standard_ok m e
  · exact reference_ok h e

def finish (ms : List Matrix) (es : List Example) (bs : Array Block) (s : String) :=
  let ts := (s.splitOn "\n").toArray
  let ms' := ms.toArray
  let es' := es.toArray
  (bs.zipIdx).all fun bi =>
    match ts[bi.2]? with
    | some t => solveOne ms' es' t bi.1
    | none => false

theorem finish_ok {ms es bs s} (m : Standards S ms) (h : Certified S es) (p : finish ms es bs s) :
    AllLarger S bs := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hb
  have step := Array.all_eq_true.mp p i (by simpa using hi)
  simp only [Array.getElem_zipIdx,Nat.zero_add] at step
  split at step
  · exact solveOne_ok m h step
  · contradiction

end Rayo.Edge
