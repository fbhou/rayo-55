import Rayo.Checker.Bridge
namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u

/-- A reference assertion proved directly over the full set universe.
For positive examples the four supported inputs are 0, 1, {1}, {0,{1}}. -/
inductive Claim where
  | fails | emptySet | unit | pairless | hole
  deriving DecidableEq, Repr

structure Ref where
  claim : Claim
  b : Block

namespace Claim
def obj {S : Type u} [Frame S] : Claim → S
  | .fails => zero
  | .emptySet => zero
  | .unit => sing zero
  | .pairless => sing (sing zero)
  | .hole => pair zero (sing (sing zero))

def domain : Claim → Diagram.Domain
  | .fails => .ordinal
  | .emptySet => .zero
  | _ => .unrestricted
end Claim

local infix:50 " ∈ᵥ " => Frame.mem

namespace Ref

def Valid (S : Type u) [Frame S] (r : Ref) : Prop :=
  match r.claim with
  | .fails => ∀ n : Nat, ¬r.b.holds (num (n+2) : S)
  | k => r.b.holds (k.obj : S)

def tests (r : Ref) (b : Block) : Bool :=
  let positive := r.claim != .fails
  Tape.bridge r.b b r.claim.domain positive positive

variable {S : Type u} [Frame S]

theorem Claim_not_target (k : Claim) (n : Nat) : (k.obj : S) ≠ num (n+2) := by
  cases k with
  | fails | emptySet => exact (nz _).symm
  | unit | pairless => exact (not_single _ _).symm
  | hole =>
    intro h
    change pair (zero : S) (sing (sing zero)) = num (n+2) at h
    have e : sing (zero : S) ∈ᵥ pair zero (sing (sing zero)) := h.symm ▸ mem1 (S := S) n
    rcases pmem.mp e with a|a
    · exact apart zero a.symm
    · exact apart _ a

theorem transfers {r : Ref} (hr : Valid S r) {b} (h : tests r b) : Avoids (S := S) b.holds := by
  rcases r with ⟨k,a⟩
  by_cases e : k = .fails
  · subst k
    exact Tape.move_ord (input := false) (output := false) (a := a) h hr
  · have ha : a.holds (k.obj : S) := by cases k <;> first | exact hr | contradiction
    have hd : k.domain.holds (k.obj : S) := by cases k <;> first | exact trivial | rfl | contradiction
    have hb : Tape.bridge a b k.domain true true := by simpa [tests,show (k != Claim.fails) = true from bne_iff_ne.mpr e] using h
    have v : b.holds (k.obj : S) := Tape.bridge_ok hb hd ha
    exact fun n hu => Claim_not_target _ _ (hu.2 _ v)

end Ref

namespace Tape
variable {S : Type u} [Frame S]
def HasProof (S : Type u) [Frame S] (hs : List Block) (rs : List Ref) :=
  (∀ b ∈ hs, Avoids (S := S) b.holds) ∧ (∀ r ∈ rs, Ref.Valid S r)

def lastCheck (hs : Array Block) (rs : Array Ref) (s : String) (b : Block) : Bool :=
  let t := s.toUTF8
  if byte t 0 == 0 then (extra t b 1 == some t.size)
  else if byte t 0 == 1 then (proxy t b 1 == some t.size)
  else if byte t 0 == 2 then
    match rs[(word t 1).1]? with
    | some r => r.tests b
    | none => false
  else
    match hs[(word t 1).1]? with
    | some a => sameTree 16 a b
    | none => false

theorem lastCheck_ok [Images S] [Unions S] {hs rs} (good : HasProof S hs rs) {s b}
    (h : lastCheck hs.toArray rs.toArray s b) : Avoids (S := S) b.holds := by
  unfold lastCheck at h
  dsimp only at h
  split at h
  · exact extra_ok _ _ _ _ (beq_iff_eq.mp h)
  split at h
  · exact proxy_ok _ _ _ _ (beq_iff_eq.mp h)
  split at h
  · split at h
    · next r eq =>
      exact Ref.transfers (good.2 r (by simpa using Array.mem_of_getElem? eq)) h
    · contradiction
  · split at h
    · next a eq =>
      rw [←sameTree_ok _ _ _ h]
      exact good.1 a (by simpa using Array.mem_of_getElem? eq)
    · contradiction

def verifyList (hs : List Block) (rs : List Ref) (bs : Array Block) (s : String) :=
  let ts := (s.splitOn "\n").toArray
  (bs.zipIdx).all fun bi =>
    match ts[bi.2]? with
    | some t => lastCheck hs.toArray rs.toArray t bi.1
    | none => false

theorem verifyList_ok [Images S] [Unions S] {hs rs bs s} (good : HasProof S hs rs)
    (pass : verifyList hs rs bs s) : AllAvoid S bs := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hb
  have step := Array.all_eq_true.mp pass i (by simpa using hi)
  simp only [Array.getElem_zipIdx,Nat.zero_add] at step
  split at step
  · exact lastCheck_ok good step
  · contradiction

end Tape
end Rayo.Checker
