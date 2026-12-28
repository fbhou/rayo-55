import Proofs.Finish
import Rayo.Parsing
import Rayo.Universe

/-! Public threshold theorems, including an interpretation with no abstract
set operations left as hypotheses. -/
namespace Rayo
open Rayo55 Iterative
universe u

theorem raw_threshold (S : Type u) [Frame S] [Images S] [Unions S] (n : Nat) :
    (∃ m, 2 ≤ m ∧ RawNamed S n m) ↔ 55 ≤ n := by
  constructor
  · rintro ⟨m,hm,raw⟩
    obtain ⟨p,hw,hl,hp⟩ := (names_iff S n m).mp raw
    exact Nat.le_trans (Proofs.shortest S hw hm hp) hl
  · exact fun h => ⟨2,Nat.le_refl _,(names_iff S n 2).mpr (two_named S h)⟩

theorem global_threshold (n : Nat) : 3 ≤ rayo V.{u} n ↔ 55 ≤ n :=
  Proofs.threshold V n

theorem global_raw (n : Nat) : (∃ m, 2 ≤ m ∧ RawNamed V.{u} n m) ↔ 55 ≤ n :=
  raw_threshold V n

theorem global_single_free (n : Nat) :
    (∃ m, 2 ≤ m ∧ OnlyX V.{u} n m) ↔ 55 ≤ n := by
  simpa only [onlyX_iff,names_iff] using global_raw.{u} n

theorem global_tokens (n : Nat) :
    (∃ m, 2 ≤ m ∧ TokenName V.{u} n m) ↔ 55 ≤ n := by
  simpa only [tokens_iff,names_iff] using global_raw.{u} n

theorem global_plateau {n : Nat} (a : 30 ≤ n) (b : n ≤ 54) : rayo V.{u} n = 2 :=
  Proofs.plateau V a b

theorem sharp : rayo V.{u} 54 = 2 ∧ 3 ≤ rayo V.{u} 55 :=
  ⟨global_plateau (by decide) (by decide),(global_threshold _).mpr (Nat.le_refl _)⟩

end Rayo
