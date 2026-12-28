import Rayo.Edge.Claims

namespace Rayo.Edge.Help
open Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

theorem noSingleCycle {a b : S} (ab : a ∈ᵥ b) : ¬sing b ∈ᵥ a :=
  fun sa => no_three ab (self_s _) sa

theorem bottom {a : S} (e : a ≠ zero) :
    ∃ b, b ∈ᵥ a ∧ ∀ c, Relation.TransGen mem c b → ¬c ∈ᵥ a := by
  obtain ⟨t,ht⟩ := ne_iff_mem.mp e
  exact minimal (fun z => z ∈ᵥ a) t ht

theorem only_empty {a : S} (h : ∀ b, b ∈ᵥ a → False) : a = zero := eq_empty h

omit [Frame S] in
theorem dneg {p : S → Prop} (h : ¬ ∀ t, ¬p t) : ∃ t, p t :=
  Classical.byContradiction fun z => h fun t ht => z ⟨t,ht⟩

theorem chain1 {a : S} (a0 : a ≠ zero) (a1 : a ≠ sing zero) :
    ∃ b c, b ∈ᵥ a ∧ c ∈ᵥ b := long_chain a0 a1

theorem seen_not_eq {a b : S} (m : a ∈ᵥ b) : b ≠ a := (ne_of_mem m).symm

theorem within_set {a : S} {P : S → S → Prop}
    (h : ¬∃ c, ¬∃ d, d ∈ᵥ a ∧ ¬(c ∈ᵥ a ∧ ¬P c d)) :
    (∃ c, c ∈ᵥ a) ∧ ∀ c, c ∈ᵥ a → ∃ d, d ∈ᵥ a ∧ P c d := by
  have f := unrestricted.mp h
  constructor
  · obtain ⟨d,m,_⟩ := f zero
    exact ⟨d,m⟩
  · intro c hc
    obtain ⟨d,da,k⟩ := f c
    exact ⟨d,da,Classical.byContradiction fun z => k ⟨hc,z⟩⟩

theorem avoid_upward (x a : S) : ∃ b, ¬b ∈ᵥ a ∧ b ≠ a ∧
    ∀ c, c ∈ᵥ b → pair c x ∈ᵥ b ∧ x ∈ᵥ c := by
  let b := orbit (pair a x) (fun y => pair y x)
  have m : pair a x ∈ᵥ b := start_in _ _
  refine ⟨b,no_three (fst_p _ _) m,(path_ne (.tail (.single (fst_p _ _)) m)).symm,?_⟩
  intro c hc
  refine ⟨next_in hc,?_⟩
  rcases in_orbit hc with h|⟨v,h⟩ <;> rw [h] <;> exact snd_p _ _

theorem one_not_two : sing (zero : S) ≠ num 2 := (not_single _ _).symm

end Rayo.Edge.Help
