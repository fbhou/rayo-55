import Proofs.Coverage
import Proofs.Templates
import Proofs.Hand

/-! End-to-end results for the non-strict symbol budget.
The only computational premises in the final proof are closed Lean decisions
about the bundled records and the finite enumeration. -/
namespace Rayo.Proofs
open Rayo55 Rayo.Checker Rayo.Checker.Tape
universe u
variable (S : Type u) [Frame S] [Images S] [Unions S]

def solutions : String := include_str "../evidence/solutions.dat"

theorem exceptions_checked : AllAvoid S exceptions :=
  verifyList_ok (hs := hand) (rs := templates) (s := solutions)
    ⟨hand_checked,templates_checked⟩ (by native_decide)

theorem lower54 : Lower S 54 := lower_of_exceptions (exceptions_checked S)

theorem shortest {p : Form} (scope : p.within 1) {m : Nat} (bound : 2 ≤ m)
    (name : UniqueAt p.holds (num m : S)) : 55 ≤ p.len := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le bound
  rw [Nat.add_comm] at name
  exact lower54 S p scope (by omega) n name

theorem threshold (b : Nat) : 3 ≤ rayo S b ↔ 55 ≤ b :=
  threshold_of_lower (lower54 S) b

theorem plateau {b : Nat} (lo : 30 ≤ b) (hi : b ≤ 54) : rayo S b = 2 :=
  plateau_of_lower (lower54 S) lo hi

theorem first : 3 ≤ rayo S 55 ∧ ∀ b, 3 ≤ rayo S b → 55 ≤ b :=
  ⟨upper55 S (Nat.le_refl _),fun b => (threshold S b).mp⟩

end Rayo.Proofs
