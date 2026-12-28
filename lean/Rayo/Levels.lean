import Rayo.Root
namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] [Images S]
local infix:50 " ∈ᵥ " => Frame.mem

def invol (f : S → S) := ∀ x, f (f x) = x

omit [Frame S] [Images S] in
theorem invol.inj {f : S → S} (h : invol f) {x y} (e : f x = f y) : x = y :=
  (h x).symm.trans ((congrArg f e).trans (h y))

theorem invol.onImage {f : S → S} (h : invol f) : invol (image f) := by
  intro x
  rw [image_image,show f ∘ f = id from funext h,image_id]

/-- Code 0 is the identity on a component left untouched. Code 1 is the
bottom permutation. Each further step applies the pointwise image. -/
def tower (f : S → S) : Nat → S → S
  | 0 => id
  | 1 => f
  | n+2 => image (tower f (n+1))

theorem invol.tower_invol {f : S → S} (h : invol f) (n : Nat) : invol (tower f n) := by
  cases n with
  | zero => exact fun _ => rfl
  | succ n =>
    induction n with
    | zero => exact h
    | succ n ih => exact ih.onImage

noncomputable def exchange (x y : S) : S → S := by
  classical
  exact fun v => if v = x then y else if v = y then x else v

omit [Frame S] [Images S] in
theorem invol_exchange (x y : S) : invol (exchange x y) := by
  classical
  intro v
  by_cases h : v = x
  · subst v
    by_cases e : y = x <;> simp [exchange,e]
  by_cases e : v = y
  · subst v; simp [exchange,h]
  · simp [exchange,h,e]

theorem tower_move (n : Nat) (x : S) (hx : x = num (n+2)) :
    tower (exchange zero x) 3 x ≠ x := by
  classical
  have hm : tower (exchange zero x) 2 (sing zero) ∈ᵥ tower (exchange zero x) 3 x :=
    in_image.mpr ⟨_,hx.symm ▸ mem1 n,rfl⟩
  have mm : x ∈ᵥ tower (exchange zero x) 2 (sing zero) :=
    in_image.mpr ⟨zero,self_s _,by simp [tower,exchange]⟩
  intro e
  rw [e] at hm
  exact cycle hm mm

def val (f : S → S) (w : Env Nat) (ρ : Env S) : Env S :=
  fun i => tower f (w i) (ρ i)

def fits (w : Env Nat) (a : Atom) : Bool :=
  let l := w a.l
  let r := w a.r
  if a.eq then l == r else (l == 0 && r == 0) || (l != 0 && r == l+1)

theorem fits_eval {w : Env Nat} {a : Atom} {f : S → S}
    (hf : invol f) (ha : fits w a) (ρ : Env S) : a.eval ρ ↔ a.eval (val f w ρ) := by
  cases e : a.eq
  · simp [fits,e] at ha
    simp only [Atom.eval,e,Bool.false_eq_true,ite_false,val]
    rcases ha with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r];rfl
    · rw [r]
      cases hn : w a.l with
      | zero => exact (l hn).elim
      | succ n => exact (in_image_iff (fun {_ _} e => (hf.tower_invol (n+1)).inj e)).symm
  · simp [fits,e] at ha
    simp only [Atom.eval,e,ite_true,val,ha]
    exact ⟨congrArg _,(hf.tower_invol _).inj⟩

namespace Block

/-- Give every binder its own number. Two siblings with disjoint scopes
need not use the same level for their first variables. -/
def extendNames (k start : Nat) (w : Env Nat) : Env Nat :=
  takeFrom k (fun i => start+i) w

def splice {α : Type} : List (Nat × (Nat → List α)) → Nat → List α
  | [], _ => []
  | (n,f)::fs,i => f i ++ splice fs (i+n)

theorem splice_mem {α : Type} {xs : List (Nat × (Nat → List α))} {t}
    (ht : t ∈ xs) (i : Nat) : ∃ j, ∀ a ∈ t.2 j, a ∈ splice xs i := by
  induction xs generalizing i with
  | nil => simp at ht
  | cons x xs ih =>
    rcases List.mem_cons.mp ht with rfl|hh
    · exact ⟨i,fun _ h => List.mem_append.mpr (.inl h)⟩
    · obtain ⟨j,hj⟩ := ih hh (i+x.1)
      exact ⟨j,fun a ha => List.mem_append.mpr (.inr (hj a ha))⟩

def edges (w : Env Nat) (start : Nat) : Block → List Atom
  | mk k as cs =>
    let u := extendNames k start w
    as.map (·.rename u) ++ splice (cs.map fun c => (c.quant,fun i => c.edges u i)) (start+k)

def graph (b : Block) := b.edges (fun _ => 0) 1

theorem permute_levels {b : Block} {f : S → S} (hf : invol f) {labels w : Env Nat} {i : Nat}
    (ok : ∀ a ∈ b.edges w i, fits labels a) (ρ : Env S) :
    b.eval ρ ↔ b.eval (val f (labels ∘ w) ρ) := by
  induction b using treeInd generalizing w i ρ with
  | node k as cs ih =>
    let u := extendNames k i w
    have child (c : Block) (hc : c ∈ cs) : ∃ j, ∀ a ∈ c.edges u j, fits labels a := by
      obtain ⟨j,hj⟩ := splice_mem
        (xs := cs.map fun c => (c.quant,fun i => c.edges u i))
        (t := (c.quant,fun i => c.edges u i))
        (List.mem_map.mpr ⟨c,hc,rfl⟩) (i+k)
      exact ⟨j,fun a ha => ok a (by rw [edges];exact List.mem_append.mpr (.inr (hj a ha)))⟩
    let T := val f (labels ∘ u)
    have sub (σ : Env S) : body as cs eval σ ↔ body as cs eval (T σ) := by
      constructor
      · rintro ⟨ha,hd⟩
        constructor
        · intro a h
          have ho : fits (labels ∘ u) a :=
            ok (a.rename u) (by rw [edges];exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,h,rfl⟩)))
          exact (fits_eval hf ho σ).mp (ha a h)
        · intro c hc
          obtain ⟨j,hj⟩ := child c hc
          exact (not_congr (ih c hc hj σ)).mp (hd c hc)
      · rintro ⟨ha,hd⟩
        constructor
        · intro a h
          have ho : fits (labels ∘ u) a :=
            ok (a.rename u) (by rw [edges];exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,h,rfl⟩)))
          exact (fits_eval hf ho σ).mpr (ha a h)
        · intro c hc
          obtain ⟨j,hj⟩ := child c hc
          exact (not_congr (ih c hc hj σ)).mpr (hd c hc)
    have base (σ : Env S) : drop k (T σ) = val f (labels ∘ w) (drop k σ) := by
      funext j
      have hu : u (j+k) = w j := congrFun (drop_take k (fun j => i+j) w) j
      simp only [drop,T,val,Function.comp_apply,hu]
    rw [eval_mk,eval_mk]
    constructor
    · rintro ⟨σ,e,hσ⟩
      exact ⟨T σ,by rw [base,e],(sub σ).mp hσ⟩
    · rintro ⟨σ,e,hσ⟩
      refine ⟨T σ,?_,(sub σ).mp hσ⟩
      rw [base,e]
      funext j
      exact hf.tower_invol _ _

theorem levels_avoid {b : Block} {w : Env Nat} (hw : w 0 = 3)
    (ok : ∀ a ∈ b.graph, fits w a) : Avoids (S := S) b.holds := by
  intro n hu
  let x : S := num (n+2)
  have m := (permute_levels (b := b) (w := fun _ => 0) (i := 1)
    (invol_exchange zero x) ok (fun _ => x)).mp hu.1
  simp only [Function.comp_def,hw] at m
  exact tower_move n x rfl (hu.2 _ m)

end Block
end Rayo
