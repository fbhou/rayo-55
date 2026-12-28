import Rayo.Saturate

namespace Rayo.Block
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] {C : Env S → Prop} {n k i j : Nat}
    {as : List Atom} {cs : List Block}
local infix:50 " ∈ᵥ " => Frame.mem

def pin (i j : Nat) : Rewrite := fun d a =>
  if a.r = i+d then ⟨a.l,j+d,true⟩ else a

theorem pin_id {e : Event} (ht : ¬touches i e) :
    pin i j e.d e.a = e.a := ite_eq_right (fun he => ht (.inr he))

theorem pin_eval {e : Event} (r : rhs i e) (ξ : Env S) :
    (pin i j e.d e.a).eval ξ ↔ ξ e.a.l = ξ (j+e.d) := by
  simp [pin,r.2.1,Atom.eval]

/-- One positive membership in the binder's own block lets us shrink the
witness to a singleton. Negative occurrences thereby become inequalities. -/
theorem Tight.unpinned (h : Tight n C (.mk k as cs)) (hi : i < k)
    (ha : Atom.mk j i false ∈ as) (hr : ∀ e ∈ events as cs, touches i e → rhs i e) :
    ∃ e ∈ events as cs, touches i e ∧ e.pos = true ∧ e.a.l ≠ j+e.d := by
  apply Classical.byContradiction
  intro bad
  have ji : j ≠ i := h.no_self ha
  have sj : j < k+n := by
    have s := h.valid
    rw [scope] at s
    exact (s.1 _ ha).1
  refine h.cannot_drop hi (pin i j) ?_ ?_ ?_
  · intro d a hx
    unfold pin
    split
    · exact ⟨hx.1,by dsimp;omega⟩
    · exact hx
  · intro ρ σ he hb e hm
    by_cases ht : touches i e
    · have r := hr e hm ht
      intro ξ η hh
      have l := hh.except he _ r.2.2
      have v := hh.except he (j+e.d) (by omega)
      have fs : ξ (j+e.d) ∈ᵥ ξ (i+e.d) := by
        rw [hh.left,hh.left]
        exact hb.1 _ ha
      rw [pin_eval r]
      simp only [unchanged,Atom.eval,r.1,r.2.1,Bool.false_eq_true,ite_false,←v,←l]
      cases hp : e.pos
      · intro eq
        rw [eq]
        exact fs
      · intro _
        have z : e.a.l = j+e.d := Classical.byContradiction fun ne => bad ⟨e,hm,ht,hp,ne⟩
        rw [z]
    · exact unaffected he ht rfl (pin_id ht)
  · intro ρ
    let σ := changeAt i (sing (ρ j)) ρ
    have he : ExceptAt i ρ σ := except_change _ _ _
    refine ⟨σ,he,fun e hm => ?_⟩
    by_cases ht : touches i e
    · have r := hr e hm ht
      intro ξ η hh
      have l := hh.except he _ r.2.2
      have si : η (i+e.d) = sing (ρ j) := (hh.right i).trans (by simp [σ,changeAt])
      rw [pin_eval r]
      apply Oriented.of_iff
      simp [unchanged,Atom.eval,r.1,r.2.1,l,hh.left,si,smem]
    · exact unaffected he ht (pin_id ht) rfl

end Rayo.Block
