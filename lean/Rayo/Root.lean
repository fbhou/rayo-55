import Rayo.Pin

namespace Rayo.Block
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

def pureAt (p : Bool) : Block → Prop
  | mk k _ cs => (k = 0 ∨ p = true) ∧ (∀ c ∈ cs, c.pureAt (!p))

def pureTest (p : Bool) : Block → Bool
  | mk k _ cs => (k == 0 || p) && cs.all (pureTest (!p))

theorem pureTest_iff (b : Block) (p) : b.pureTest p ↔ b.pureAt p := by
  induction b using treeInd generalizing p with
  | node k as cs ih =>
    rw [pureTest,pureAt]
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true]
    exact and_congr Iff.rfl (forall_congr' fun c => forall_congr' fun hc => ih c hc _)

theorem no_neg {b : Block} (h : b.negs = 0) : b.pureAt true := by
  cases b with | mk k as cs =>
  cases cs with
  | nil => simp [pureAt]
  | cons c cs => simp [negs] at h

theorem pure_transfer [Images S] {b : Block} {p : Bool} (h : b.pureAt p) (ρ : Env S) :
    Oriented p (b.eval ρ) (b.eval (bump ∘ ρ)) := by
  induction b using treeInd generalizing p ρ with
  | node k as cs ih =>
    rw [pureAt] at h
    have step (σ : Env S) :
        Oriented p (body as cs eval σ) (body as cs eval (bump ∘ σ)) := by
      apply Oriented.and
      · apply Oriented.all
        intro a _
        apply Oriented.of_iff
        simp only [Atom.eval,Function.comp_apply,bump_mem]
        split
        · exact ⟨congrArg bump,bump_inj⟩
        · exact Iff.rfl
      · apply Oriented.all
        intro c hc
        exact (ih c hc (h.2 c hc) _).neg
    rw [eval_mk,eval_mk]
    rcases h.1 with e|e
    · subst k
      rw [bind_zero,bind_zero]
      exact step _
    · subst p
      rintro ⟨σ,e,hs⟩
      subst ρ
      exact ⟨bump ∘ σ,rfl,step _ hs⟩

theorem pure_avoids [Images S] {b : Block} {p : Bool} (h : b.pureAt p) :
    Avoids (S := S) b.holds := by
  have move (m : Nat) : Oriented p (b.holds (num m : S)) (b.holds (num (m+1) : S)) := by
    simpa only [holds,Function.comp_def,bump_num] using pure_transfer h (fun _ => num m : Env S)
  intro n u
  cases p
  · exact ne_of_mem (step _) (u.2 _ (move (n+1) u.1))
  · exact ne_of_mem (step _) (u.2 _ (move (n+2) u.1)).symm

def oneWay (p : Bool) (e : Event) : Prop :=
  touches 0 e → rhs 0 e ∧ e.pos = p

theorem scan_scope {b : Block} {n d p} (h : b.scope (d+n)) :
    ∀ e ∈ b.scan d p, e.a.within (e.d+n) := by
  induction b using treeInd generalizing d p with
  | node k as cs ih =>
    rw [scope,←Nat.add_assoc] at h
    simp only [scan,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap]
    exact ⟨h.1,fun c hc => ih c hc (h.2 c hc)⟩

theorem scan_mono {b : Block} {p : Bool} (s : b.scope 1) (h : ∀ e ∈ b.scan 0 true, oneWay p e)
    {x y : S} (xy : ∀ u, Oriented p (u ∈ᵥ x) (u ∈ᵥ y)) :
    b.holds x → b.holds y := by
  let ρ : Env S := fun _ => x
  let σ : Env S := fun _ => y
  have ha : Above 0 ρ σ ρ σ := ⟨rfl,rfl,by simp⟩
  have hh : ∀ e ∈ b.scan 0 true, Preserves unchanged unchanged ρ σ e := by
    intro e he ξ η hs
    have hw := h e he
    obtain ⟨hl',hr'⟩ := scan_scope (d := 0) (n := 1) s e he
    by_cases ht : touches 0 e
    · obtain ⟨⟨m,r,l⟩,hp⟩ := hw ht
      simp only [Nat.zero_add] at r l
      have hl : e.a.l < e.d := by omega
      rw [hp]
      simp only [unchanged,Atom.eval,m,Bool.false_eq_true,ite_false,r,hs.2.2 _ hl]
      have lx : ξ e.d = x := by simpa using hs.left 0
      have ly : η e.d = y := by simpa using hs.right 0
      rw [lx,ly]
      exact xy _
    · apply Oriented.of_iff
      apply Atom.eval_congr
      · exact hs.2.2 _ (by simp [touches] at ht; dsimp [unchanged]; omega)
      · exact hs.2.2 _ (by simp [touches] at ht; dsimp [unchanged]; omega)
  have z := edit_transfer (b := b) ha hh
  rw [edit_same] at z
  exact z

theorem monotone_avoids {b : Block} {p : Bool} (s : b.scope 1)
    (h : ∀ e ∈ b.scan 0 true, oneWay p e) : Avoids (S := S) b.holds := by
  intro n hu
  cases p
  · have t : b.holds (num (n+1) : S) := scan_mono s h
      (fun _ ht => ins.mpr (.inr ht)) hu.1
    exact ne_of_mem (step _) (hu.2 _ t)
  · have t : b.holds (num (n+2+1) : S) := scan_mono s h
      (fun _ ht => ins.mpr (.inr ht)) hu.1
    exact ne_of_mem (step _) (hu.2 _ t).symm

end Rayo.Block
