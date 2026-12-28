import Rayo.Drop

namespace Rayo.Block
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] {C : Env S → Prop} {n k i : Nat} {as : List Atom} {cs : List Block}
local infix:50 " ∈ᵥ " => Frame.mem

def fixed (i : Nat) (p : Bool) : Rewrite := fun d a =>
  if a.l = i+d ∨ a.r = i+d then ⟨0,0,p⟩ else a

theorem fixed_eval {i : Nat} {p : Bool} {e : Event} (t : touches i e) (ρ : Env S) :
    (fixed i p e.d e.a).eval ρ ↔ p := by
  unfold touches at t
  cases p <;> simp [fixed,t,Atom.eval,ir]

theorem fixed_id {i : Nat} {p : Bool} {e : Event} (t : ¬touches i e) :
    fixed i p e.d e.a = e.a := ite_eq_right t

theorem Tight.no_force (h : Tight n C (.mk k as cs)) (hi : i < k) (p : Bool)
    (same : ∀ e ∈ events as cs, touches i e → e.pos = p)
    (sat : ∀ ρ : Env S, ∃ σ, ExceptAt i ρ σ ∧
      ∀ e ∈ events as cs, touches i e → ∀ ξ, drop e.d ξ = σ → (e.a.eval ξ ↔ p)) : False := by
  refine h.cannot_drop hi (fixed i p) ?_ ?_ ?_
  · intro d a ha
    unfold fixed
    split
    · exact ⟨by dsimp;omega,by dsimp;omega⟩
    · exact ha
  · intro ρ σ he _ e hm
    by_cases ht : touches i e
    · intro ξ η _
      rw [same _ hm ht]
      have hx := fixed_eval (p := p) ht η
      cases p
      · exact fun z => (Bool.false_ne_true (hx.mp z)).elim
      · exact fun _ => hx.mpr rfl
    · exact unaffected he ht rfl (fixed_id ht)
  · intro ρ
    obtain ⟨σ,he,hw⟩ := sat ρ
    refine ⟨σ,he,fun e hm => ?_⟩
    by_cases ht : touches i e
    · intro ξ η hξ
      exact .of_iff ((fixed_eval ht ξ).trans (hw _ hm ht η hξ.2.1).symm)
    · exact unaffected he ht (fixed_id ht) rfl

def rhs (i : Nat) (e : Event) :=
  e.a.eq = false ∧ e.a.r = i+e.d ∧ e.a.l ≠ i+e.d

theorem Tight.positive_rhs (h : Tight n C (.mk k as cs)) (hi : i < k)
    (hr : ∀ e ∈ events as cs, touches i e → rhs i e) :
    ∃ e ∈ events as cs, touches i e ∧ e.pos = true := by
  apply Classical.byContradiction
  intro bad
  refine h.no_force hi false ?_ ?_
  · intro e he ht
    exact Bool.eq_false_iff.mpr fun hp => bad ⟨e,he,ht,hp⟩
  · intro ρ
    refine ⟨_,except_change i zero ρ,fun e he ht ξ eq => ?_⟩
    obtain ⟨m,r,_⟩ := hr e he ht
    have hd : ξ (i+e.d) = zero := (congrFun eq i).trans (by simp [changeAt])
    simp [Atom.eval,m,r,hd,empty]

theorem Tight.unbounded_rhs (h : Tight n C (.mk k as cs)) (hi : i < k)
    (hr : ∀ e ∈ events as cs, touches i e → rhs i e ∧ e.pos = true) :
    ∃ e ∈ events as cs, touches i e ∧ e.a.l < e.d := by
  apply Classical.byContradiction
  intro bad
  refine h.no_force hi true (fun e he ht => (hr e he ht).2) ?_
  intro ρ
  let js := (events as cs).map (fun e => e.a.l-e.d)
  let z := ofList (js.map ρ)
  refine ⟨_,except_change i z ρ,fun e he ht ξ eq => ?_⟩
  obtain ⟨⟨m,r,l⟩,_⟩ := hr e he ht
  have le : e.d ≤ e.a.l := Nat.le_of_not_gt fun hl => bad ⟨e,he,ht,hl⟩
  have hd : ξ (i+e.d) = z := (congrFun eq i).trans (by simp [changeAt])
  have hv : ξ e.a.l = ρ (e.a.l-e.d) := by
    have := congrFun eq (e.a.l-e.d)
    simpa only [drop,Nat.sub_add_cancel le,changeAt,ite_eq_right (show e.a.l-e.d ≠ i by omega)] using this
  have hj : e.a.l-e.d ∈ js := List.mem_map.mpr ⟨e,he,rfl⟩
  have hz : ρ (e.a.l-e.d) ∈ᵥ z := mem_ofList.mpr (List.mem_map.mpr ⟨_,hj,rfl⟩)
  simp [Atom.eval,m,r,hd,hv,hz]

/-- A single occurrence whose other endpoint was available at binding time.
When the local is required to be a member, the other set could be empty. -/
theorem Tight.leaf (h : Tight n C (.mk k as cs)) (hi : i < k) {e : Event}
    (ht : touches i e) (only : ∀ f ∈ events as cs, touches i f → f = e)
    (ne : e.a.l ≠ e.a.r) (old : e.d ≤ e.a.l ∧ e.d ≤ e.a.r) :
    e.a.eq = false ∧ e.a.l = i+e.d ∧ e.pos = true := by
  apply Classical.byContradiction
  intro bad
  refine h.no_force hi e.pos (fun f hf ft => congrArg Event.pos (only f hf ft)) ?_
  intro ρ
  have aux (v : S) (hv : ∀ ξ : Env S, drop e.d ξ = changeAt i v ρ → (e.a.eval ξ ↔ e.pos)) :
      ∃ σ, ExceptAt i ρ σ ∧ ∀ f ∈ events as cs, touches i f → ∀ ξ, drop f.d ξ = σ →
        (f.a.eval ξ ↔ e.pos) := by
    refine ⟨_,except_change i v ρ,fun f hf ft => ?_⟩
    rw [only f hf ft]
    exact hv
  have change (v : S) (ξ : Env S) (hξ : drop e.d ξ = changeAt i v ρ)
      (j : Nat) (hj : e.d ≤ j) : ξ j = if j = i+e.d then v else ρ (j-e.d) := by
    have H := congrFun hξ (j-e.d)
    simpa only [drop,changeAt,Nat.sub_add_cancel hj,show (j-e.d = i) = (j = i+e.d) by
      apply propext;omega] using H
  rcases ht with l|r
  · have r : e.a.r ≠ i + e.d := by omega
    let y := ρ (e.a.r-e.d)
    by_cases p : e.pos = true
    · have he : e.a.eq = true := by
        cases eq : e.a.eq
        · exact (bad ⟨eq,l,p⟩).elim
        · rfl
      apply aux y
      intro ξ hξ
      rw [Atom.eval,change y ξ hξ e.a.l old.1,change y ξ hξ e.a.r old.2]
      simp [he,l,r,p,y]
    · by_cases he : e.a.eq = true
      · apply aux (sing y)
        intro ξ hξ
        have neq := (apart y).symm
        simp only [Atom.eval,he,ite_true,change _ ξ hξ e.a.l old.1,change _ ξ hξ e.a.r old.2,
          ite_eq_left l,ite_eq_right r]
        exact iff_of_false neq p
      · apply aux y
        intro ξ hξ
        simp only [Atom.eval,ite_eq_right he,change _ ξ hξ e.a.l old.1,change _ ξ hξ e.a.r old.2,
          ite_eq_left l,ite_eq_right r]
        exact iff_of_false (ir y) p
  · have l : e.a.l ≠ i + e.d := by omega
    let y := ρ (e.a.l-e.d)
    by_cases he : e.a.eq = true
    · by_cases p : e.pos = true
      · apply aux y
        intro ξ hξ
        rw [Atom.eval,change y ξ hξ e.a.l old.1,change y ξ hξ e.a.r old.2]
        simp [he,l,r,p,y]
      · apply aux (sing y)
        intro ξ hξ
        simp only [Atom.eval,he,ite_true,change _ ξ hξ e.a.l old.1,change _ ξ hξ e.a.r old.2,
          ite_eq_right l,ite_eq_left r]
        exact iff_of_false (apart y) p
    · by_cases p : e.pos = true
      · apply aux (sing y)
        intro ξ hξ
        simp only [Atom.eval,ite_eq_right he,change _ ξ hξ e.a.l old.1,change _ ξ hξ e.a.r old.2,
          ite_eq_right l,ite_eq_left r]
        exact iff_of_true (self_s y) p
      · apply aux zero
        intro ξ hξ
        simp only [Atom.eval,ite_eq_right he,change _ ξ hξ e.a.l old.1,change _ ξ hξ e.a.r old.2,
          ite_eq_right l,ite_eq_left r]
        exact iff_of_false (empty y) p

end Rayo.Block
