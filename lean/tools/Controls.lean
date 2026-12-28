import Rayo.Parsing
import Rayo.RefTools
import Rayo.Universe

/-! Two independent, exact positive controls. The first is the string in
the original Rayo55 repository. The second is the separately found formula.
No bytes supplied to the rejection checker can eliminate either one. -/
namespace Rayo.Controls
open Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples
universe u
local infix:50 " ∈ᵥ " => Frame.mem

def published : Expr :=
  .ex 1 (.ex 2 (.conj
    (.conj (.atom 1 2 false) (.conj (.atom 1 0 false) (.atom 2 0 false)))
    (.neg (.ex 3 (.ex 4 (.conj (.atom 3 4 false)
      (.conj (.atom 4 0 false) (.neg (.atom 1 3 true)))))))))

def render : Token → Char
  | .var 3 => 'c'
  | .var 4 => 'd'
  | t => renderSmall t

def source := String.ofList (published.tokens.map render)
#guard source == (include_str "../../formula.txt").trimAscii.toString

set_option maxRecDepth 4096 in
theorem source_literal :
    source = "∃a(∃b(((a∈b∧(a∈x∧b∈x))∧(¬∃c(∃d((c∈d∧(d∈x∧(¬a=c)))))))))" := rfl
theorem source_length : published.tokens.length = 55 := rfl
theorem both_parse : Expr.read published.tokens = some published ∧
    Expr.read (Form.two.named 1).tokens = some (Form.two.named 1) :=
  ⟨Expr.read_iff.mpr rfl,Expr.read_iff.mpr rfl⟩

theorem no_trailing (p : Expr) (t : Token) :
    Expr.read (p.tokens ++ [t]) ≠ some p := by
  intro e
  have h := congrArg List.length (Expr.read_iff.mp e)
  simp at h

theorem source_scope : published.within [0] := by simp [published,Expr.within]

theorem source_names_two (S : Type u) [Frame S] : UniqueAt published.holds (num 2 : S) := by
  change UniqueAt (fun x : S => ∃ a b, (a ∈ᵥ b ∧ a ∈ᵥ x ∧ b ∈ᵥ x) ∧
    ¬∃ c d, c ∈ᵥ d ∧ d ∈ᵥ x ∧ ¬a = c) (num 2)
  have elems (t : S) : t ∈ᵥ num 2 ↔ t = zero ∨ t = sing zero := by
    change t ∈ᵥ succ (sing zero) ↔ _
    rw [ins,smem,or_comm]
  constructor
  · refine ⟨zero,sing zero,⟨self_s _,mem0 _,mem1 _⟩,?_⟩
    rintro ⟨c,d,cd,dx,ne⟩
    rcases (elems d).mp dx with rfl|rfl
    · exact empty _ cd
    · exact ne (smem.mp cd).symm
  · rintro x ⟨a,b,⟨ab,ax,bx⟩,h⟩
    have bound (d : S) (dx : d ∈ᵥ x) : d = zero ∨ d = sing a :=
      singleton_or_empty fun c cd => Classical.byContradiction fun e => h ⟨c,d,cd,dx,Ne.symm e⟩
    have az := (bound a ax).resolve_right (apart a)
    subst a
    have be := (bound b bx).resolve_left (ne_iff_mem.mpr ⟨_,ab⟩)
    subst b
    apply Frame.ext
    intro t
    rw [elems]
    exact ⟨bound t,fun k => k.elim (fun e => e.symm ▸ ax) (fun e => e.symm ▸ bx)⟩

theorem cannot_reject_two {p : Form} (h : UniqueAt p.holds (num 2 : Iterative.V.{u}))
    (data : ByteArray) (i : Nat) : Tape.check data p.block i = none := by
  cases t : Tape.check data p.block i with
  | none => rfl
  | some j =>
    have ht := Tape.sound (S := Iterative.V.{u}) data p.block i j t
    have e : (p.block.holds : Iterative.V.{u} → Prop) = p.holds :=
      funext fun _ => propext (p.block_eval _)
    rw [e] at ht
    exact (ht 0 h).elim

theorem protects_published (data : ByteArray) (i : Nat) :
    Tape.check data (published.compile [0]).block i = none := by
  apply cannot_reject_two.{0}
  rw [Expr.compile_holds source_scope]
  exact source_names_two _

theorem protects_alternate (data : ByteArray) (i : Nat) :
    Tape.check data Form.two.block i = none :=
  cannot_reject_two.{0} Form.two_unique data i

#print axioms source_names_two
#print axioms protects_published
#print axioms protects_alternate
end Rayo.Controls
