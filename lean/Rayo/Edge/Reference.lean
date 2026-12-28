import Rayo.Edge.Bridge
namespace Rayo.Edge
open Rayo55 Rayo55.Frame Rayo55.Boundary Rayo.Checker
universe u
variable {S : Type u} [Frame S]

def disj (p q : Form) := Form.neg (.conj (.neg p) (.neg q))

theorem disj_iff (p q : Form) (ρ : Env S) :
    (disj p q).eval ρ ↔ p.eval ρ ∨ q.eval ρ := by
  classical
  constructor
  · intro h
    by_cases e : p.eval ρ
    · exact .inl e
    · exact .inr (Classical.byContradiction fun z => h ⟨e,z⟩)
  · exact fun h v => h.elim v.1 v.2

def equivalent (m : Matrix) (b : Block) (ids : List Nat) : Bool :=
  let r := rearrange m ids
  let u := b.form.front
  r.body.q == 0 && Five.implies .unrestricted r u && Five.implies .unrestricted u r

theorem equivalent_ok {m : Matrix} {b ids} (e : equivalent m b ids) :
    (b.holds : S → Prop) = m.holds := by
  simp only [equivalent,Bool.and_eq_true,beq_iff_eq] at e
  have hq := b.form.front_ok.spec.2.1
  funext x
  apply propext
  rw [b.matrix_iff,←rearrange_iff m ids]
  exact ⟨Five.transfer e.2 hq e.1.1 trivial,Five.transfer e.1.2 e.1.1 hq trivial⟩

def Standards (S : Type u) [Frame S] (ms : List Matrix) :=
  ∀ m ∈ ms, Larger (S := S) m.holds

def fromStandard (ms : Array Matrix) (t : ByteArray) (p : Nat) (b : Block) :=
  let ij := Tape.word t p
  match ms[ij.1]? with
  | some m => equivalent m b (Tape.names t ij.2).1
  | none => false

theorem standard_ok {ms : List Matrix} (good : Standards S ms) {t p b}
    (h : fromStandard ms.toArray t p b) : Larger (S := S) b.holds := by
  unfold fromStandard at h
  dsimp only at h
  split at h
  · next m he =>
    rw [equivalent_ok h]
    exact good m (by simpa using Array.mem_of_getElem? he)
  · contradiction

end Rayo.Edge
