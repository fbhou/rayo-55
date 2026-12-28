import Rayo.Structural

namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u}

def Oriented (p : Bool) (A B : Prop) : Prop := if p then A → B else B → A

theorem Oriented.refl {p : Bool} {A : Prop} : Oriented p A A := by
  cases p <;> exact id

theorem Oriented.of_iff {p : Bool} {A B : Prop} (h : A ↔ B) : Oriented p A B := by
  cases p
  · exact h.mpr
  · exact h.mp

theorem Oriented.and {p : Bool} {A B C D : Prop} (h : Oriented p A B) (k : Oriented p C D) :
    Oriented p (A ∧ C) (B ∧ D) := by
  cases p <;> exact fun ⟨a,b⟩ => ⟨h a,k b⟩

theorem Oriented.neg {p : Bool} {A B : Prop} (h : Oriented (!p) A B) :
    Oriented p (¬A) (¬B) := by
  cases p <;> exact fun hn he => hn (h he)

theorem Oriented.all {α : Type} {p : Bool} {l : List α} {P Q : α → Prop}
    (h : ∀ a ∈ l, Oriented p (P a) (Q a)) :
    Oriented p (∀ a ∈ l, P a) (∀ a ∈ l, Q a) := by
  cases p <;> exact fun z a ha => h a ha (z a ha)

theorem Oriented.bind {p : Bool} {k : Nat} {P Q : Env S → Prop} {ρ σ : Env S}
    (h : ∀ ξ : Env S, Oriented p (P (takeFrom k ξ ρ)) (Q (takeFrom k ξ σ))) :
    Oriented p (Rayo.bind k P ρ) (Rayo.bind k Q σ) := by
  cases p
  · rintro ⟨ξ,e,hξ⟩
    subst σ
    refine ⟨takeFrom k ξ ρ,drop_take _ _ _,h ξ ?_⟩
    simpa only [take_drop]
  · rintro ⟨ξ,e,hξ⟩
    subst ρ
    refine ⟨takeFrom k ξ σ,drop_take _ _ _,h ξ ?_⟩
    simpa only [take_drop]

/-- The first d parameters are bound strictly below the point of comparison. -/
structure Event where
  d : Nat
  pos : Bool
  a : Atom
  deriving Repr, DecidableEq

def Above (d : Nat) (ρ σ ξ η : Env S) : Prop :=
  drop d ξ = ρ ∧ drop d η = σ ∧ ∀ i, i < d → ξ i = η i

theorem Above.extend {d : Nat} {ρ σ ξ η : Env S} (h : Above d ρ σ ξ η) (k : Nat) (τ : Env S) :
    Above (k+d) ρ σ (takeFrom k τ ξ) (takeFrom k τ η) := by
  refine ⟨?_,?_,?_⟩
  · rw [←drop_drop,drop_take,h.1]
  · rw [←drop_drop,drop_take,h.2.1]
  · intro i hi
    unfold takeFrom
    split
    · rfl
    · exact h.2.2 _ (by omega)

abbrev Rewrite := Nat → Atom → Atom
def unchanged : Rewrite := fun _ a => a
def Preserves [Frame S] (f g : Rewrite) (ρ σ : Env S) (e : Event) : Prop :=
  ∀ ξ η, Above e.d ρ σ ξ η → Oriented e.pos ((f e.d e.a).eval ξ) ((g e.d e.a).eval η)

namespace Block

def scan (d : Nat) (p : Bool) : Block → List Event
  | mk k as cs => (as.map fun a => ⟨k+d,p,a⟩) ++ cs.flatMap fun c => c.scan (k+d) (!p)

def events (as : List Atom) (cs : List Block) : List Event :=
  (as.map fun a => ⟨0,true,a⟩) ++ cs.flatMap (scan 0 false)

def edit (f : Rewrite) (d : Nat) : Block → Block
  | mk k as cs => mk k (as.map (f (k+d))) (cs.map (·.edit f (k+d)))

@[simp] theorem edit_same (b : Block) (d : Nat) : b.edit unchanged d = b := by
  induction b using treeInd generalizing d with
  | node k as cs ih =>
    rw [edit]
    have he : cs.map (·.edit unchanged (k+d)) = cs :=
      (List.map_congr_left (g := id) fun c hc => ih c hc _).trans (List.map_id _)
    rw [he]
    exact congrArg (fun z => mk k z cs) (List.map_id as)

@[simp] theorem edit_weight (b : Block) (f : Rewrite) (d : Nat) :
    (b.edit f d).weight = b.weight := by
  induction b using treeInd generalizing d with
  | node k as cs ih =>
    rw [edit,weight,weight,List.length_map,List.map_map]
    congr 2
    exact List.map_congr_left fun c hc => congrArg (· + 3) (ih c hc _)

def Bounded (n : Nat) (f : Rewrite) := ∀ d a, Atom.within (d+n) a → (f d a).within (d+n)

theorem edit_scope {b : Block} {n d : Nat} {f : Rewrite} (h : b.scope (d+n))
    (hf : Bounded n f) : (b.edit f d).scope (d+n) := by
  induction b using treeInd generalizing d with
  | node k as cs ih =>
    rw [scope,←Nat.add_assoc] at h
    simp only [edit,scope,←Nat.add_assoc,List.forall_mem_map]
    exact ⟨fun a ha => hf _ _ (h.1 a ha),fun c hc => ih c hc (h.2 c hc)⟩

variable [Frame S]

theorem edit_transfer {f g : Rewrite} {ρ σ ξ η : Env S} {d p} {b : Block}
    (h : Above d ρ σ ξ η) (hf : ∀ e ∈ b.scan d p, Preserves f g ρ σ e) :
    Oriented p ((b.edit f d).eval ξ) ((b.edit g d).eval η) := by
  induction b using treeInd generalizing ξ η d p with
  | node k as cs ih =>
    rw [scan] at hf
    rw [edit,edit,eval_mk,eval_mk]
    apply Oriented.bind
    intro τ
    have tt := h.extend k τ
    simp only [body,List.forall_mem_map]
    apply Oriented.and
    · apply Oriented.all
      intro a ha
      exact hf ⟨k+d,p,a⟩ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))) _ _ tt
    · apply Oriented.all
      intro c hc
      apply Oriented.neg
      exact ih c hc tt fun e he => hf e
        (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c,hc,he⟩)))

def edited (as : List Atom) (cs : List Block) (f : Rewrite) (ρ : Env S) :=
  body (as.map (f 0)) (cs.map (·.edit f 0)) eval ρ

theorem edited_same (as : List Atom) (cs : List Block) (ρ : Env S) :
    edited as cs unchanged ρ ↔ body as cs eval ρ := by
  simp only [edited,body,List.forall_mem_map,edit_same]
  rfl

theorem edited_transfer {f g : Rewrite} {ρ σ : Env S} {as cs}
    (hf : ∀ e ∈ events as cs, Preserves f g ρ σ e) :
    edited as cs f ρ → edited as cs g σ := by
  have h : Above 0 ρ σ ρ σ := ⟨rfl,rfl,by simp⟩
  simp only [edited,body,List.forall_mem_map]
  rintro ⟨ha,hc⟩
  constructor
  · intro a hmem
    have e := hf ⟨0,true,a⟩ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,hmem,rfl⟩))) ρ σ h
    exact e (ha a hmem)
  · intro c hmem he
    exact hc c hmem (edit_transfer (p := false) (b := c) (f := f) (g := g) h
      (fun e k => hf e (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c,hmem,k⟩)))) he)

end Block
end Rayo
