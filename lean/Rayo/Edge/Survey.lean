import Rayo.Edge.Schedule
import Rayo.Checker.Packed

namespace Rayo.Edge
open Rayo55 Rayo55.Frame Rayo55.Boundary Rayo.Checker Checker.Tape
universe u
variable {S : Type u} [Frame S]

theorem weaker {P : S → Prop} (h : Avoids P) : Larger P := fun n => h (n+1)

def AllLarger (S : Type u) [Frame S] (bs : Array Block) :=
  ∀ b ∈ bs, Larger (S := S) b.holds

variable [Images S] [Unions S]

theorem accept_record {gaps} (h : AllLarger S gaps) {t b p q}
    (he : record (lookup gaps) t b p = some q) : Larger (S := S) b.holds := by
  unfold record at he
  dsimp only at he
  obtain ⟨u,hu,_⟩ := Option.bind_eq_some_iff.mp he
  split at hu
  · unfold lookup at hu
    split at hu
    next i j e =>
      split at hu
      · contradiction
      · next a ha =>
        split at hu
        · next hs =>
          rw [←sameTree_ok _ _ _ hs]
          exact h _ (Array.mem_of_getElem? ha)
        · contradiction
  · exact weaker (Tape.sound _ _ _ _ hu)

theorem accept_index {gaps} (h : AllLarger S gaps) (d t b p q)
    (e : consumer (lookup gaps) d t b p = some q) : Larger (S := S) b.holds := by
  unfold consumer at e
  split at e
  · split at e
    next i j eq =>
      obtain ⟨u,_,hu⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨r,he,_⟩ := Option.bind_eq_some_iff.mp hu
      exact accept_record h he
  · contradiction

def Done (S : Type u) [Frame S] (a b : Nat) :=
  ∀ i (hi : i < all.length), a ≤ i → i < b → Tested S all[i]

omit [Images S] [Unions S] in
theorem Done.join {a b c} (p : Done S a b) (q : Done S b c) : Done S a c := by
  intro i hi le lt
  by_cases h : i < b
  · exact p i hi le h
  · exact q i hi (Nat.le_of_not_gt h) lt

omit [Images S] [Unions S] in
theorem Done.total {b} (p : Done S 0 b) (h : all.length ≤ b) : Tested S all.flatten := by
  intro x hx w hs
  obtain ⟨l,hl,he⟩ := List.mem_flatten.mp hs
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hl
  exact p i hi (Nat.zero_le _) (Nat.lt_of_lt_of_le hi h) x hx w he

omit [Images S] [Unions S] in
theorem regional {a b : Nat} (p : Tested S (region a b)) : Done S a b := by
  intro i hi le lt x hx w he
  apply p x hx w
  apply List.mem_flatten.mpr
  refine ⟨_,?_,he⟩
  have v : i-a < ((all.take b).drop a).length := by
    rw [List.length_drop,List.length_take]
    omega
  refine List.mem_iff_getElem.mpr ⟨i-a,v,?_⟩
  rw [List.getElem_drop,List.getElem_take]
  congr 1
  omega

def packed (a b : Nat) (bs : Array Block) (d t : String) :=
  check (region a b) (consumer (lookup bs) (dictionary d) t.toUTF8) 0 == some t.toUTF8.size

theorem packed_ok {a b bs d t} (h : AllLarger S bs) (p : packed a b bs d t) :
    Done S a b :=
  regional (checked (accept_index h (dictionary d) t.toUTF8)
    ⟨0,t.toUTF8.size,beq_iff_eq.mp p⟩)

end Rayo.Edge
