import Rayo.Sets
namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u}

/-- true is existential. Environments are in reverse binder order. -/
def quantify (b : Bool) (P : S → Prop) : Prop := if b then ∃ x, P x else ∀ x, P x

def run : List Bool → (Env S → Prop) → Env S → Prop
  | [], P, ρ => P ρ
  | b::bs, P, ρ => quantify b fun x => run bs P (push x ρ)

theorem quant_congr {b : Bool} {P Q : S → Prop} (h : ∀ x, P x ↔ Q x) :
    quantify b P ↔ quantify b Q := by
  cases b
  · exact forall_congr' h
  · exact exists_congr h

theorem quant_neg (b : Bool) (P : S → Prop) :
    quantify (!b) (fun x => ¬P x) ↔ ¬quantify b P := by
  cases b <;> simp [quantify, Classical.not_forall]

theorem run_neg (bs : List Bool) (P : Env S → Prop) (ρ : Env S) :
    run (bs.map (!·)) (fun σ => ¬P σ) ρ ↔ ¬run bs P ρ := by
  induction bs generalizing ρ with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    simp only [List.map_cons,run]
    exact (quant_congr fun x => ih (push x ρ)).trans (quant_neg b _)

theorem run_append (as bs : List Bool) (P : Env S → Prop) (ρ : Env S) :
    run (as ++ bs) P ρ ↔ run as (run bs P) ρ := by
  induction as generalizing ρ with
  | nil => exact Iff.rfl
  | cons a as ih => exact quant_congr fun x => ih (push x ρ)

theorem run_and [Frame S] (bs : List Bool) (P : Env S → Prop) (Q : Prop) (ρ : Env S) :
    run bs (fun σ => P σ ∧ Q) ρ ↔ run bs P ρ ∧ Q := by
  induction bs generalizing ρ with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    simp only [run]
    refine (quant_congr (Q := fun x => run bs P (push x ρ) ∧ Q) fun x => ih _).trans ?_
    cases b
    · exact ⟨fun h => ⟨fun x => (h x).1,(h zero).2⟩, fun ⟨h,hq⟩ x => ⟨h x,hq⟩⟩
    · exact ⟨fun ⟨x,h,hq⟩ => ⟨⟨x,h⟩,hq⟩,fun ⟨⟨x,h⟩,hq⟩ => ⟨x,h,hq⟩⟩

def lifts (n : Nat) (f : Nat → Nat) (i : Nat) := if i < n then i else f (i-n) + n

theorem lifts_step (f : Nat → Nat) (n : Nat) :
    lifts n (Form.lift f) = lifts (n+1) f := by
  funext i
  by_cases h : i ≤ n
  · rcases Nat.lt_or_eq_of_le h with h|h
    · simp [lifts,h,Nat.lt_succ_of_lt h]
    · subst i; simp [lifts,Form.lift]
  · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ i by omega)
    subst i
    rw [show n+1+j = n+(j+1) by omega]
    unfold lifts
    simp [Form.lift, show ¬n+(j+1) < n by omega, show ¬n+(j+1) < n+1 by omega,
      show n+(j+1)-(n+1) = j by omega, Nat.add_comm, Nat.add_left_comm]

theorem run_lifts (bs : List Bool) (f : Nat → Nat) (P : Env S → Prop) (ρ : Env S) :
    run bs (fun σ => P (σ ∘ lifts bs.length f)) ρ ↔ run bs P (ρ ∘ f) := by
  induction bs generalizing ρ f with
  | nil => simp [run,lifts, Function.comp_def]
  | cons b bs ih =>
    rw [List.length_cons,← lifts_step]
    apply quant_congr
    intro x
    have e : push x ρ ∘ Form.lift f = push x (ρ ∘ f) := by
      funext i
      cases i <;> rfl
    simpa only [e] using ih (Form.lift f) (push x ρ)

theorem run_pair [Frame S] (as bs : List Bool) (P Q : Env S → Prop) (ρ : Env S) :
    run (as ++ bs) (fun σ => P (fun i => σ (i+bs.length)) ∧
      Q (σ ∘ lifts bs.length (· + as.length))) ρ ↔ run as P ρ ∧ run bs Q ρ := by
  have extra : ∀ (ts : List Bool) (f : Env S → Prop) (Y : Env S → Prop) (σ : Env S),
      run ts (fun τ => f (fun i => τ (i + ts.length)) ∧ Y τ) σ ↔ f σ ∧ run ts Y σ := by
    intro ts f Y σ
    induction ts generalizing σ f with
    | nil => exact Iff.rfl
    | cons b ts ih =>
      simp only [List.length_cons, run, Nat.add_succ]
      have aux (x : S) : run ts (fun τ => f (fun i => τ (Nat.succ (i+ts.length))) ∧ Y τ) (push x σ)
          ↔ f σ ∧ run ts Y (push x σ) :=
        by simpa only [Nat.add_one, Nat.succ_add, push_succ] using
          ih (f := fun ρ => f (fun i => ρ (i+1))) (push x σ)
      refine (quant_congr aux).trans ?_
      cases b
      · exact ⟨fun h => ⟨(h zero).1,fun x => (h x).2⟩,fun ⟨h,hq⟩ x => ⟨h,hq x⟩⟩
      · exact ⟨fun ⟨x,h,hq⟩ => ⟨h,⟨x,hq⟩⟩,fun ⟨h,⟨x,hq⟩⟩ => ⟨x,h,hq⟩⟩
  rw [run_append]
  have e : run bs (fun σ => P (fun i => σ (i+bs.length)) ∧
      Q (σ ∘ lifts bs.length (· + as.length))) =
      fun σ => P σ ∧ run bs Q (fun i => σ (i+as.length)) := by
    funext σ
    exact propext ((extra bs P _ σ).trans
      (and_congr Iff.rfl (run_lifts bs (· + as.length) Q σ)))
  rw [e]
  have e' : (fun σ : Env S => P σ ∧ run bs Q (fun i => σ (i+as.length))) =
      fun σ => run bs Q (fun i => σ (i+as.length)) ∧ P σ :=
    funext fun _ => propext and_comm
  rw [e']
  exact (extra as (run bs Q) P ρ).trans and_comm

end Rayo
