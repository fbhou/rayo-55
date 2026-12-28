import Rayo.RefTools

namespace Rayo.Edge
open Rayo55 Rayo55.Frame Rayo.Checker Rayo.Examples
universe u
variable {S : Type u} [Frame S] [Images S]
local infix:50 " ∈ᵥ " => Frame.mem

/-- Make a second version of t with an extra marker D. The image of a
set containing t has both the original t and its marked copy. -/
noncomputable def duplicate (D t : S) : S → S := by
  classical
  exact (Frame.founded (S := S)).fix fun x g =>
    if t ∈ᵥ x then add (add D t) (Images.collect x g) else Images.collect x g

theorem duplicate_eq (D t x : S) [Decidable (t ∈ᵥ x)] :
    duplicate D t x =
    if t ∈ᵥ x then add (add D t) (image (duplicate D t) x) else image (duplicate D t) x := by
  classical
  unfold duplicate
  rw [WellFounded.fix_eq]
  by_cases h : t ∈ᵥ x <;> simp only [h,ite_true,ite_false] <;> rfl

theorem duplicate_mem {D t x y : S} : y ∈ᵥ duplicate D t x ↔
    (y = add D t ∧ t ∈ᵥ x) ∨ ∃ z, z ∈ᵥ x ∧ y = duplicate D t z := by
  classical
  rw [duplicate_eq]
  by_cases h : t ∈ᵥ x <;> simp [h,insert_iff]

theorem duplicate_fixed (D : S) {t x : S} (h : ¬Relation.TransGen mem t x) :
    duplicate D t x = x := by
  classical
  induction x using (Frame.founded (S := S)).induction with
  | h x ih =>
    have ht : ¬t ∈ᵥ x := fun e => h (.single e)
    rw [duplicate_eq,ite_eq_right ht]
    exact (image_congr x (g := id) (fun a ha => ih a ha fun e => h (.tail e ha))).trans (image_id _)

theorem duplicate_high (D t x : S) :
    duplicate D t x = x ∨ Relation.TransGen mem D (duplicate D t x) := by
  classical
  induction x using (Frame.founded (S := S)).induction with
  | h x ih =>
    by_cases e : t ∈ᵥ x
    · have m : add D t ∈ᵥ duplicate D t x := duplicate_mem.mpr (.inl ⟨rfl,e⟩)
      exact .inr (.tail (.single ((insert_iff _ _ _).mpr (.inl rfl))) m)
    by_cases c : ∃ y, y ∈ᵥ x ∧ duplicate D t y ≠ y
    · obtain ⟨y,hy,h⟩ := c
      exact .inr (.tail ((ih y hy).resolve_left h) (duplicate_mem.mpr (.inr ⟨y,hy,rfl⟩)))
    · left
      rw [duplicate_eq,ite_eq_right e]
      exact (image_congr x (g := id) (fun a ha =>
        Classical.byContradiction fun z => c ⟨a,ha,z⟩)).trans (image_id _)

variable {D t x y : S}

theorem avoid_D (t : S) (hx : x ∈ᵥ D) : duplicate D t x ≠ D := by
  rcases duplicate_high D t x with e|p
  · rw [e];exact ne_of_mem hx
  · exact (path_ne p).symm

theorem avoid_copy (tr : Trans D) (t : S) (hx : x ∈ᵥ D) : duplicate D t x ≠ add D t := by
  intro e
  have m : D ∈ᵥ add D t := (insert_iff _ _ _).mpr (.inl rfl)
  have v := m
  rw [←e] at v
  rcases duplicate_mem.mp v with ⟨eq,_⟩|⟨a,ha,eq⟩
  · exact ne_of_mem m eq
  · exact avoid_D t (tr ha hx) eq.symm

theorem duplicate_inj (tr : Trans D) (hx : x ∈ᵥ D) (hy : y ∈ᵥ D)
    (e : duplicate D t x = duplicate D t y) : x = y := by
  induction x using (Frame.founded (S := S)).induction generalizing y with
  | h x ih =>
    apply Frame.ext
    intro a
    constructor
    · intro ha
      have h : duplicate D t a ∈ᵥ duplicate D t x := duplicate_mem.mpr (.inr ⟨a,ha,rfl⟩)
      rw [e] at h
      rcases duplicate_mem.mp h with ⟨eq,_⟩|⟨b,hb,eq⟩
      · exact (avoid_copy tr t (tr ha hx) eq).elim
      · exact (ih a ha (tr ha hx) (tr hb hy) eq).symm ▸ hb
    · intro ha
      have h : duplicate D t a ∈ᵥ duplicate D t y := duplicate_mem.mpr (.inr ⟨a,ha,rfl⟩)
      rw [←e] at h
      rcases duplicate_mem.mp h with ⟨eq,_⟩|⟨b,hb,eq⟩
      · exact (avoid_copy tr t (tr ha hy) eq).elim
      · exact ih b hb (tr hb hx) (tr ha hy) eq.symm ▸ hb

theorem duplicate_edge (tr : Trans D) (t : S) (hx : x ∈ᵥ D) (hy : y ∈ᵥ D) :
    x ∈ᵥ y ↔ duplicate D t x ∈ᵥ duplicate D t y := by
  refine ⟨fun h => duplicate_mem.mpr (.inr ⟨_,h,rfl⟩),?_⟩
  intro h
  rcases duplicate_mem.mp h with ⟨eq,_⟩|⟨b,hb,eq⟩
  · exact (avoid_copy tr t hx eq).elim
  · exact (duplicate_inj tr hx (tr hb hy) eq).symm ▸ hb

theorem duplicate_same (tr : Trans D) (t : S) (hx : x ∈ᵥ D) (hy : y ∈ᵥ D) :
    Same x y (duplicate D t x) (duplicate D t y) :=
  ⟨⟨congrArg _,duplicate_inj tr hx hy⟩,duplicate_edge tr t hx hy,duplicate_edge tr t hy hx⟩

theorem copy_same (tr : Trans D) (hx : x ∈ᵥ D) (ht : t ∈ᵥ D) (ne : x ≠ t) :
    Same x t (duplicate D t x) (add D t) := by
  refine ⟨iff_of_false ne (avoid_copy tr t hx),?_,?_⟩
  · have h := duplicate_edge tr t hx ht
    rw [duplicate_fixed D (no_path (a := t))] at h
    rw [insert_iff,or_iff_right (avoid_D t hx)]
    exact h
  · constructor
    · exact fun m => duplicate_mem.mpr (.inl ⟨rfl,m⟩)
    · intro e
      rcases duplicate_mem.mp e with ⟨_,m⟩|⟨b,hb,eq⟩
      · exact m
      · exact (avoid_copy tr t (tr hb hx) eq.symm).elim

variable [Unions S]

theorem copy_response (ρ : Env S) (tr : Trans D) (hρ : ∀ i, ρ i ∈ᵥ D)
    (ht : t ∈ᵥ D) (ne : ∀ i, ρ i ≠ t) :
    Game SameEnv [false] ρ (duplicate D t ∘ ρ) := by
  intro d
  have same : SameEnv ρ (duplicate D t ∘ ρ) :=
    fun i j => duplicate_same tr t (hρ i) (hρ j)
  by_cases p : d = add D t
  · subst d
    exact ⟨t,same.push (fun i => copy_same tr (hρ i) ht (ne i))⟩
  by_cases old : ∃ a, a ∈ᵥ D ∧ d = duplicate D t a
  · obtain ⟨a,ha,rfl⟩ := old
    exact ⟨a,same.push (fun i => duplicate_same tr t (hρ i) ha)⟩
  let b := add D (select D (fun u => duplicate D t u ∈ᵥ d))
  have db : D ∈ᵥ b := (insert_iff _ _ _).mpr (.inl rfl)
  refine ⟨b,same.push (fun i => ?_)⟩
  have u := hρ i
  refine ⟨iff_of_false (path_ne (.tail (.single u) db)) (fun e => old ⟨ρ i,u,e.symm⟩),?_,
    iff_of_false (no_three u db) ?_⟩
  · simp [b,insert_iff,ne_of_mem u,u]
  · intro e
    rcases duplicate_mem.mp e with ⟨e,_⟩|⟨v,hv,q⟩
    · exact p e
    · exact old ⟨v,tr hv u,q⟩

omit [Unions S] in
theorem changes (h : x ∈ᵥ D) (m : t ∈ᵥ x) : duplicate D t x ≠ x := by
  have a : add D t ∈ᵥ duplicate D t x := duplicate_mem.mpr (.inl ⟨rfl,m⟩)
  intro e
  rw [e] at a
  exact no_three a h ((insert_iff _ _ _).mpr (.inl rfl))

end Rayo.Edge
