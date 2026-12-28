import Rayo.Checker.Lookup

namespace Rayo.Checker.Tape
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]

def jobs := Shape.headers.flatMap batches

theorem jobs_complete {s : Shape} (h : s ∈ Shape.schedule) : s ∈ jobs.flatten := by
  obtain ⟨v,hv,hs⟩ := List.mem_flatMap.mp h
  change s ∈ casesOf v at hs
  rw [←split_flat (casesOf v)] at hs
  obtain ⟨l,hl,hsl⟩ := List.mem_flatten.mp hs
  exact List.mem_flatten.mpr ⟨l,List.mem_flatMap.mpr ⟨v,hv,hl⟩,hsl⟩

def region (a b : Nat) := ((jobs.take b).drop a).flatten

def Done (S : Type u) [Frame S] (a b : Nat) : Prop :=
  ∀ i (hi : i < jobs.length), a ≤ i → i < b → Rules.Tested S rules jobs[i]

theorem Done.join {a b c} (p : Done S a b) (q : Done S b c) : Done S a c := by
  intro i hi le lt
  by_cases h : i < b
  · exact p i hi le h
  · exact q i hi (Nat.le_of_not_gt h) lt

theorem Done.all {b} (p : Done S 0 b) (h : jobs.length ≤ b) : Rules.Tested S rules Shape.schedule := by
  intro x hx w hs
  obtain ⟨l,hl,he⟩ := List.mem_flatten.mp (jobs_complete hs)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hl
  exact p i hi (Nat.zero_le _) (Nat.lt_of_lt_of_le hi h) x hx w he

theorem regional {a b : Nat} (p : Rules.Tested S rules (region a b)) : Done S a b := by
  intro i hi le lt x hx w he
  apply p x hx w
  apply List.mem_flatten.mpr
  refine ⟨_,?_,he⟩
  have v : i-a < ((jobs.take b).drop a).length := by
    rw [List.length_drop,List.length_take]
    omega
  refine List.mem_iff_getElem.mpr ⟨i-a,v,?_⟩
  rw [List.getElem_drop,List.getElem_take]
  congr 1
  omega

def testRegion (a b : Nat) (gaps : Array Block) (text : String) : Bool :=
  batchCheck (lookup gaps) (region a b) text.toUTF8

theorem region_ok [Images S] [Unions S] {a b : Nat} {gaps t} (h : AllAvoid S gaps)
    (p : testRegion a b gaps t) : Done S a b :=
  regional (batch_ok (lookup_ok h) p)

end Rayo.Checker.Tape
