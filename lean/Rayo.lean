import EdgeProofs.Finish

/-! The public results are Rayo.global_tokens, Rayo.global_threshold,
Rayo.global_plateau, and Rayo.global_value. All work with the literal,
non-strict symbol budget. -/
namespace Rayo
open Iterative
universe u

theorem result :
    (∀ n, (∃ m, 2 ≤ m ∧ TokenName V.{u} n m) ↔ 55 ≤ n) ∧
    (∀ n, 3 ≤ rayo V.{u} n ↔ 55 ≤ n) ∧
    (∀ n, 30 ≤ n → n ≤ 54 → rayo V.{u} n = 2) ∧
    rayo V.{u} 55 = 3 :=
  ⟨global_tokens,global_threshold,fun _ => global_plateau,global_value⟩

end Rayo
