import Rayo.Checker.Action
import Rayo.Checker.Basis

/-! Proof streams. The decoder is not a trusted parser: the semantic
soundness theorem below holds for *every* at array and start position. -/
namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] [Images S] [Unions S]

namespace Tape

/-- Printable one-byte words, with a six-digit escape for larger masks. -/
@[inline] def byte (t : ByteArray) (p : Nat) := (t[p]?.getD 0).toNat - 33

def word (t : ByteArray) (p : Nat) : Nat × Nat :=
  let a := byte t p
  if a == 93 then
    ((List.range 6).foldl (fun x j => x*64 + byte t (p+j+1)) 0,p+7)
  else (a,p+1)

def names (t : ByteArray) (p : Nat) : List Nat × Nat :=
  let n := byte t p
  ((List.range n).map (fun i => byte t (p+1+i)),p+1+n)

def action (t : ByteArray) (p : Nat) : Action × Nat :=
  match byte t p with
  | 0 => (.clash,p+1)
  | 1 =>
    let xs := names t (p+2)
    (.fire (byte t (p+1)) xs.1,xs.2)
  | 2 => (.eq (byte t (p+1)) (byte t (p+2)),p+3)
  | 3 => (.mem (byte t (p+1)) (byte t (p+2)),p+3)
  | 4 => (.empty (byte t (p+1)),p+2)
  | 5 => (.small (byte t (p+1)),p+2)
  | 6 =>
    let xs := names t (p+3)
    (.finite (byte t (p+1)) (byte t (p+2)) xs.1,xs.2)
  | 7 => (.minimum (byte t (p+1)),p+2)
  | 8 => (.limit,p+1)
  | 9 => (.cap,p+1)
  | 10 => (.marker,p+1)
  | 11 =>
    let a := word t (p+1)
    (.make a.1 0,a.2)
  | _ =>
    let a := word t (p+1)
    let b := word t a.2
    (.make a.1 b.1,b.2)

def runWith (read : Nat → State → Option (List State × Nat)) (size : Nat) : Nat → List State → Nat → Option Nat
  | _, [], p => if p ≤ size then some p else none
  | 0, _::_, _ => none
  | fuel+1, s::ss, p =>
    if p < size then
      match read p s with
      | none => none
      | some (out,q) => runWith read size fuel (out ++ ss) q
    else none

omit [Images S] [Unions S] in
theorem runWith_closed {read size fuel ss p u} (h : runWith read size fuel ss p = some u)
    (step : ∀ s p out q, read p s = some (out,q) → Conseq S s out) : Closed S ss := by
  induction fuel generalizing ss p with
  | zero =>
    cases ss
    · exact fun _ e => (List.not_mem_nil e).elim
    · contradiction
  | succ k ih =>
    cases ss with
    | nil => exact fun _ e => (List.not_mem_nil e).elim
    | cons s ss =>
      by_cases lt : p < size
      · cases e : read p s with
        | none => simp only [runWith,lt,ite_true,e,reduceCtorEq] at h
        | some pair =>
          obtain ⟨out,q⟩ := pair
          have hr : runWith read size k (out++ss) q = some u := by
            simpa only [runWith,lt,ite_true,e] using h
          have done := ih hr
          intro v hv
          rcases List.mem_cons.mp hv with rfl|ht
          · intro hs
            obtain ⟨b,hb,hx⟩ := step _ _ _ _ e hs
            exact done b (List.mem_append.mpr (.inl hb)) hx
          · exact done v (List.mem_append.mpr (.inr ht))
      · simp only [runWith,lt,ite_false,reduceCtorEq] at h

def read (t : ByteArray) (p : Nat) (s : State) : Option (List State × Nat) :=
  let op := action t p
  (op.1.exec s).map fun out => (out,op.2)

theorem read_ok (t : ByteArray) (s : State) (p out q) (h : read t p s = some (out,q)) :
    Conseq S s out := by
  obtain ⟨z,he,eq⟩ := Option.map_eq_some_iff.mp h
  have ez : z = out := congrArg Prod.fst eq
  subst out
  exact Action.sound he

def start (b : Block) (w : World) (i : Nat) (positive : Bool) : State :=
  if positive then ⟨w,[Goal.root b i]⟩
  else (State.mk w []).affirm (Goal.root b i)

def prove (t : ByteArray) (p : Nat) (b : Block) (w : World) (i : Nat) (positive : Bool) :=
  runWith (read t) t.size t.size [start b w i positive] p

theorem prove_ok {t p b w i positive q} {ρ : Env S} (h : prove t p b w i positive = some q)
    (stable : World.Stable w ρ) (hi : i < w.n) :
    b.holds (ρ i) ↔ positive := by
  have closed := runWith_closed (S := S) h (read_ok t) _ List.mem_cons_self
  cases positive
  · exact iff_of_false (fun e => closed
      (State.Holds.affirm (s := ⟨w,[]⟩) (ρ := ρ) (g := Goal.root b i)
        ⟨stable,by simp⟩ (fun _ => hi) e)) Bool.false_ne_true
  · refine iff_of_true (Classical.byContradiction fun hn => closed ⟨ρ,stable,?_⟩) rfl
    intro g hg
    change g ∈ [Goal.root b i] at hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨fun _ => hi,hn⟩

theorem proved {t p b w i q} {ρ : Env S} (h : prove t p b w i true = some q)
    (stable : World.Stable w ρ) (hi : i < w.n) : b.holds (ρ i) :=
  (prove_ok h stable hi).mpr rfl

theorem refuted {t p b w i q} {ρ : Env S} (h : prove t p b w i false = some q)
    (stable : World.Stable w ρ) (hi : i < w.n) : ¬b.holds (ρ i) :=
  fun e => Bool.false_ne_true ((prove_ok h stable hi).mp e)

end Tape
end Rayo.Checker
