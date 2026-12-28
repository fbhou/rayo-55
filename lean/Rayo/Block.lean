import Rayo.Two
/-! Negation blocks. All locals are de Bruijn indices, youngest first.
    A single choice of the local tuple serves the atoms and every child. -/
namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u}

def drop (k : Nat) (ρ : Env S) : Env S := fun i => ρ (i+k)
def takeFrom (k : Nat) (σ ρ : Env S) : Env S :=
  fun i => if i < k then σ i else ρ (i-k)

@[simp] theorem drop_zero (ρ : Env S) : drop 0 ρ = ρ := rfl
theorem drop_drop (n m : Nat) (ρ : Env S) : drop n (drop m ρ) = drop (m+n) ρ := by
  funext i
  simp only [drop]
  congr 1
  omega

@[simp] theorem drop_take (k : Nat) (σ ρ : Env S) : drop k (takeFrom k σ ρ) = ρ := by
  funext i
  simp [drop,takeFrom, show ¬i+k < k by omega]
@[simp] theorem take_drop (k : Nat) (σ : Env S) : takeFrom k σ (drop k σ) = σ := by
  funext i
  unfold takeFrom drop
  split
  · rfl
  · congr 1; omega

theorem lifts_comp (k : Nat) (f : Nat → Nat) (ρ : Env S) :
    ρ ∘ lifts k f = takeFrom k ρ (drop k ρ ∘ f) := by
  funext i
  simp only [takeFrom,drop,lifts,Function.comp_apply]
  split <;> rfl

def bind (k : Nat) (P : Env S → Prop) (ρ : Env S) :=
  ∃ σ, drop k σ = ρ ∧ P σ

theorem bind_zero (P : Env S → Prop) (ρ : Env S) : bind 0 P ρ ↔ P ρ := by
  simp [bind]

theorem bind_succ (k : Nat) (P : Env S → Prop) (ρ : Env S) :
    bind (k+1) P ρ ↔ ∃ a, bind k P (push a ρ) := by
  constructor
  · rintro ⟨σ,e,h⟩
    subst ρ
    refine ⟨σ k,σ,?_,h⟩
    funext i
    cases i with
    | zero => simp [drop]
    | succ j => simp [drop, Nat.succ_add, Nat.add_assoc]
  · rintro ⟨a,σ,e,h⟩
    refine ⟨σ,?_,h⟩
    rw [←drop_drop 1 k,e]
    rfl

theorem bind_congr {P Q : Env S → Prop} {n : Nat} {ρ : Env S}
    (h : ∀ σ, P σ ↔ Q σ) : bind n P ρ ↔ bind n Q ρ :=
  exists_congr fun σ => and_congr Iff.rfl (h σ)

theorem bind_map (k : Nat) (f : Nat → Nat) (P : Env S → Prop) (ρ : Env S) :
    bind k (fun σ => P (σ ∘ lifts k f)) ρ ↔ bind k P (ρ ∘ f) := by
  constructor
  · rintro ⟨σ,h,e⟩
    exact ⟨_,by rw [lifts_comp,drop_take,h],e⟩
  · rintro ⟨σ,h,e⟩
    refine ⟨takeFrom k σ ρ,drop_take _ _ _,?_⟩
    have H : takeFrom k σ ρ ∘ lifts k f = σ := by
      rw [lifts_comp,drop_take,← h]
      funext i
      simp only [takeFrom,drop]
      split
      · simp [*]
      · congr 1; omega
    exact (congrArg P H).mpr e

theorem bind_pair (k j : Nat) (P Q : Env S → Prop) (ρ : Env S) :
    bind (k+j) (fun σ => P (σ ∘ lifts k (· + j)) ∧ Q (drop k σ)) ρ ↔
      bind k P ρ ∧ bind j Q ρ := by
  constructor
  · rintro ⟨σ,h,hp,hq⟩
    have hd : drop j (drop k σ) = ρ := by rw [drop_drop,h]
    refine ⟨⟨_,?_,hp⟩,⟨_,hd,hq⟩⟩
    rw [lifts_comp,drop_take]
    exact hd
  · rintro ⟨⟨σ,hs,p⟩,⟨τ,ht,q⟩⟩
    refine ⟨takeFrom k σ τ, by rw [←drop_drop,drop_take,ht], ?_,by rw [drop_take];exact q⟩
    have e : takeFrom k σ τ ∘ lifts k (· + j) = σ := by
      rw [lifts_comp,drop_take]
      change takeFrom k (takeFrom k σ τ) (drop j τ) = _
      rw [ht,←hs]
      funext i
      simp only [takeFrom,drop]
      split
      · simp [*]
      · congr 1; omega
    rwa [e]

inductive Block where
  | mk (vars : Nat) (atoms : List Atom) (kids : List Block)
  deriving Repr

namespace Block
def vars : Block → Nat | .mk k _ _ => k
def atoms : Block → List Atom | .mk _ as _ => as
def kids : Block → List Block | .mk _ _ cs => cs

def weight : Block → Nat
  | mk k as cs => 4*k + 6*as.length + (cs.map fun c => c.weight + 3).sum

def quant : Block → Nat
  | mk k _ cs => k + (cs.map quant).sum

def leaves : Block → Nat
  | mk _ as cs => as.length + (cs.map leaves).sum

def negs : Block → Nat
  | mk _ _ cs => (cs.map fun c => c.negs + 1).sum

def scope (n : Nat) : Block → Prop
  | mk k as cs => (∀ a ∈ as, a.within (k+n)) ∧ (∀ c ∈ cs, c.scope (k+n))

def rename (f : Nat → Nat) : Block → Block
  | mk k as cs => mk k (as.map (·.rename (lifts k f))) (cs.map (·.rename (lifts k f)))

def body [Frame S] (as : List Atom) (cs : List Block)
    (val : Block → Env S → Prop) (ρ : Env S) : Prop :=
  (∀ a ∈ as, a.eval ρ) ∧ (∀ c ∈ cs, ¬val c ρ)

def eval [Frame S] : Block → Env S → Prop
  | mk k as cs, ρ => bind k (fun σ => (∀ a ∈ as, a.eval σ) ∧ (∀ c ∈ cs, ¬c.eval σ)) ρ

def holds [Frame S] (b : Block) (x : S) : Prop := b.eval (fun _ => x)

@[simp] theorem eval_mk [Frame S] {k as cs} {ρ : Env S} :
    (mk k as cs).eval ρ ↔ bind k (body as cs eval) ρ := by rw [eval]; rfl

theorem unroll (b : Block) : b = mk b.vars b.atoms b.kids := by cases b; rfl

@[elab_as_elim] theorem treeInd {motive : Block → Prop}
    (node : ∀ k as cs, (∀ c ∈ cs, motive c) → motive (mk k as cs)) :
    ∀ b, motive b := by
  intro b
  match b with
  | mk k as cs => exact node k as cs fun c hc => treeInd node c
termination_by b => b
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp +arith)

theorem cost (b : Block) : b.weight = 4*b.quant + 6*b.leaves + 3*b.negs := by
  induction b using treeInd with
  | node k as cs ih =>
    simp only [weight,quant,leaves,negs]
    induction cs with
    | nil => simp
    | cons c cs ic =>
      have h := ih c (by simp)
      have t := ic (fun d hd => ih d (by simp [hd]))
      simp only [List.map_cons,List.sum_cons]
      omega

theorem lifts_bound {n m : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i < m)
    (k : Nat) : ∀ i, i < k+n → lifts k f i < k+m := by
  intro i hi
  unfold lifts
  split
  · omega
  · have := h (i-k) (by omega); omega

theorem scope_rename {n m : Nat} {f : Nat → Nat} {b : Block} (s : b.scope n)
    (h : ∀ i, i < n → f i < m) : (b.rename f).scope m := by
  induction b using treeInd generalizing f n m with
  | node k as cs ih =>
    rw [scope] at s
    rw [rename,scope]
    constructor
    · intro a hmap
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmap
      exact ⟨lifts_bound h _ _ (s.1 a ha).1,lifts_bound h _ _ (s.1 a ha).2⟩
    · intro c hmap
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hmap
      exact ih c hc (s.2 c hc) (lifts_bound h _)

@[simp] theorem weight_rename (b : Block) (f) : (b.rename f).weight = b.weight := by
  induction b using treeInd generalizing f with
  | node k as cs ih =>
    rw [rename,weight,weight,List.length_map,List.map_map]
    congr 2
    exact List.map_congr_left fun c hc => congrArg (· + 3) (ih c hc _)

theorem eval_rename [Frame S] (b : Block) (f) (ρ : Env S) :
    (b.rename f).eval ρ ↔ b.eval (ρ ∘ f) := by
  induction b using treeInd generalizing f ρ with
  | node k as cs ih =>
    rw [rename,eval_mk,eval_mk,←bind_map]
    apply bind_congr
    intro σ
    simp only [body,List.forall_mem_map,Atom.eval_rename]
    apply and_congr Iff.rfl
    refine forall_congr' fun c => forall_congr' fun hc => ?_
    exact not_congr (ih c hc _ _)
end Block
end Rayo
