import Rayo.Checker.Fire
namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] {s : State} {out : List State}

/-- The proof language is deliberately independent of the search strategy. -/
inductive Action where
  | clash
  | fire (index : Nat) (xs : List Nat)
  | eq (i j : Nat)
  | mem (i j : Nat)
  | empty (i : Nat)
  | small (i : Nat)
  | finite (i j : Nat) (xs : List Nat)
  | minimum (i : Nat)
  | limit
  | cap
  | marker
  | make (direct covers : Mask)
  deriving Repr

def allow (e : Bool) (xs : List State) := if e then some xs else none

theorem allow_eq {e xs} (h : allow e xs = some out) : e ∧ out = xs := by
  cases e <;> simp [allow] at h ⊢
  exact h.symm

def State.accept (s : State) (e : Bool) (xs : List State) := allow (e || s.w.clash) xs

theorem State.accept_ok {e xs} (h : s.accept e xs = some out)
    (he : e → Conseq S s xs) : Conseq S s out := by
  obtain ⟨ok,rfl⟩ := allow_eq h
  rw [Bool.or_eq_true] at ok
  exact ok.elim he Conseq.contra

namespace Action

def core (s : State) : Action → Option (List State)
  | .clash => allow s.w.clash []
  | .fire i xs =>
    match s.denied[i]? with
    | none => none
    | some g => s.accept (ready s.w.tab s.w.n g xs) (Checker.fire s g xs)
  | .eq i j => allow (i < s.w.n && j < s.w.n) (separateEq s i j)
  | .mem i j => allow (i < s.w.n && j < s.w.n) (separateMem s i j)
  | .empty i => allow (i < s.w.n) (splitEmpty s i)
  | .small i => allow (i < s.w.n && 1 < s.w.n) (splitSmall s i)
  | .finite i j xs => s.accept (finiteOK s.w i j xs) (splitFinite s j xs)
  | .minimum i =>
    s.accept (i < s.w.n && s.w.tab.members s.w.n i != 0) [s.withWorld (s.w.minimum i)]
  | .limit =>
    if s.w.info.limit == 0 then some [s.withWorld s.w.envelope]
    else allow (s.w.info.limit < s.w.n) [s.withWorld s.w.below]
  | .cap => some [s.withWorld s.w.cap]
  | .marker => some [s.withWorld s.w.marker]
  | .make m c =>
    allow (subset m (low s.w.n) && subset c (low s.w.n)) [s.withWorld (s.w.make m c)]

def needsClose : Action → Bool
  | .clash | .fire .. | .finite .. | .minimum .. | .limit => true
  | _ => false

def exec (s : State) (a : Action) : Option (List State) :=
  core (if a.needsClose then s.refresh else s) a

variable [Images S] [Unions S]

theorem core_ok {a : Action} (h : core s a = some out) : Conseq S s out := by
  cases a with
  | clash => exact Conseq.contra (allow_eq h).1
  | fire i xs =>
    rw [core] at h
    split at h
    · contradiction
    · next g e =>
      exact State.accept_ok h (fun ready => fire_ok (List.mem_of_getElem? e) ready)
  | eq i j =>
    obtain ⟨e,rfl⟩ := allow_eq h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    exact separateEq_ok e.1 e.2
  | mem i j =>
    obtain ⟨e,rfl⟩ := allow_eq h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    exact separateMem_ok e.1 e.2
  | empty i =>
    obtain ⟨e,rfl⟩ := allow_eq h
    exact splitEmpty_ok (of_decide_eq_true e)
  | small i =>
    obtain ⟨e,rfl⟩ := allow_eq h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    exact splitSmall_ok e.1 e.2
  | finite i j xs => exact State.accept_ok h finite_ok
  | minimum i =>
    apply State.accept_ok h
    intro e
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at e
    exact .single (World.minimum_ext e.1 e.2)
  | limit =>
    rw [core] at h
    split at h
    · cases h
      exact .single (World.envelope_ext _ _)
    · next notzero =>
      obtain ⟨e,rfl⟩ := allow_eq h
      exact .single (World.below_ext (fun eq => notzero (beq_iff_eq.mpr eq)) (of_decide_eq_true e))
  | cap =>
    rw [core] at h
    cases h
    exact .single (World.cap_ext _ _)
  | marker =>
    rw [core] at h
    cases h
    exact .single (World.marker_ext _ _)
  | make m c =>
    obtain ⟨e,rfl⟩ := allow_eq h
    rw [Bool.and_eq_true] at e
    exact .single (World.make_ext e.1 e.2)

theorem sound {a : Action} (h : exec s a = some out) : Conseq S s out := by
  intro hs
  apply core_ok h
  split
  · exact hs.refresh
  · exact hs

end Action

def Closed (S : Type u) [Frame S] (ss : List State) := ∀ s ∈ ss, ¬State.Real S s

theorem Closed.step [Images S] [Unions S] {a : Action} {todo}
    (ho : Action.exec s a = some out) (h : Closed S (out++todo)) :
    Closed S (s::todo) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|e
  · intro hs
    obtain ⟨b,hb,hr⟩ := Action.sound ho hs
    exact h b (List.mem_append.mpr (.inl hb)) hr
  · exact h t (List.mem_append.mpr (.inr e))

end Rayo.Checker
