import Rayo.Normalize

namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]

/-- Symmetry breaking uses only exact comparison of lists of naturals. -/
abbrev Lex := List.Lex (α := Nat) (· < ·)

theorem lex_left {a b : List Nat} (h : Lex a b) (l : List Nat) :
    Lex (l ++ a) (l ++ b) := by
  induction l with
  | nil => exact h
  | cons v l ih => exact .cons ih

theorem lex_right {a b : List Nat} (h : Lex a b) (e : a.length = b.length)
    (r : List Nat) : Lex (a ++ r) (b ++ r) := by
  induction h with
  | nil => simp at e
  | rel h => exact .rel h
  | cons _ ih => exact .cons (ih (by simpa using e))

theorem lex_min {P : List Nat → Prop} (n : Nat) (h : ∃ a, P a ∧ a.length = n) :
    ∃ a, P a ∧ a.length = n ∧ ∀ b, P b → b.length = n → ¬Lex b a := by
  induction n generalizing P with
  | zero =>
    obtain ⟨l,hl,e⟩ := h
    have := List.eq_nil_of_length_eq_zero e
    subst l
    refine ⟨[],hl,rfl,?_⟩
    intro b _ _ hab
    cases hab
  | succ n ih =>
    have h' : ∃ i, ∃ l : List Nat, P (i::l) ∧ l.length = n := by
      obtain ⟨_|⟨i,l⟩,hp,he⟩ := h
      · simp at he
      · exact ⟨i,l,hp,by simpa using he⟩
    obtain ⟨i,hi,mi⟩ := least h'
    obtain ⟨l,hl,e,ml⟩ := ih (P := fun l => P (i::l)) hi
    refine ⟨i::l,hl,by simp [e],?_⟩
    intro b hb he hbl
    cases hbl with
    | nil => simp at he
    | @rel j t _ _ hji =>
      have := mi j ⟨t,hb,by simpa using he⟩
      omega
    | cons h => exact ml _ hb (by simpa using he) h

namespace Atom
def key (a : Atom) : Nat := (a.l*16 + a.r)*2 + a.eq.toNat
end Atom

namespace Block

def stamp : Block → List Nat
  | mk k as cs => k :: as.length :: cs.length :: (as.map Atom.key ++ cs.flatMap stamp)

def Better (a b : Block) : Prop :=
  a.weight < b.weight ∨
  (a.weight = b.weight ∧ a.stamp.length = b.stamp.length ∧ Lex a.stamp b.stamp)

theorem best {P : Block → Prop} (h : ∃ b, P b) :
    ∃ b, P b ∧ (∀ a, P a → b.weight ≤ a.weight) ∧ (∀ a, P a → ¬Better a b) := by
  have he : ∃ w, ∃ b, P b ∧ b.weight = w := by obtain ⟨b,hb⟩ := h; exact ⟨_,b,hb,rfl⟩
  obtain ⟨w,⟨a,ha,aw⟩,mw⟩ := least he
  obtain ⟨s,⟨b,hb,bw,e⟩,ls,ms⟩ := lex_min (P := fun s => ∃ b, P b ∧ b.weight = w ∧ b.stamp = s)
    a.stamp.length ⟨_,⟨a,ha,aw,rfl⟩,rfl⟩
  subst s
  subst w
  have lo : ∀ c, P c → b.weight ≤ c.weight := by
    intro c hc
    rw [bw]
    exact mw _ ⟨c,hc,rfl⟩
  refine ⟨b,hb,lo,?_⟩
  intro c hc better
  rcases better with lt|⟨eq,len,lex⟩
  · exact Nat.not_lt_of_ge (lo c hc) lt
  · exact ms _ ⟨c,hc,eq.trans bw,rfl⟩ (len.trans ls) lex

def context (C : Env S → Prop) (k : Nat) (as : List Atom) (cs : List Block) (σ : Env S) :=
  C (drop k σ) ∧ body as cs eval σ

structure Tight (n : Nat) (C : Env S → Prop) (b : Block) : Prop where
  nonzero : 0 < n
  valid : b.scope n
  yes : ∃ ρ, C ρ ∧ b.eval ρ
  no : ∃ ρ, C ρ ∧ ¬ b.eval ρ
  optimal : ∀ d : Block, d.scope n → (∀ ρ, C ρ → (d.eval ρ ↔ b.eval ρ)) → ¬ Better d b

def Root (S : Type u) [Frame S] (b : Block) := Tight 1 (fun _ : Env S => True) b ∧ Bad S b

theorem reduce_root {budget : Nat} (h : ∀ b, Root S b → b.weight ≤ budget+3 → False) :
    Lower S budget := by
  apply reduce
  intro b hb hw
  obtain ⟨a,ha,lo,mi⟩ := best (P := Bad S) ⟨b,hb.1⟩
  apply h a _ (Nat.le_trans (lo b hb.1) hw)
  refine ⟨⟨by decide,ha.1,?_,?_,?_⟩,ha⟩
  · apply Classical.byContradiction
    intro hh
    exact ha.2 (never fun n h => hh ⟨_,trivial,h⟩)
  · apply Classical.byContradiction
    intro hh
    exact ha.2 (always fun n => Classical.byContradiction fun hn => hh ⟨_,trivial,hn⟩)
  · intro d hd he
    have e : (d.holds : S → Prop) = a.holds := funext fun x => propext (he _ trivial)
    exact mi d ⟨hd,by rw [e];exact ha.2⟩

theorem body_extract (as : List Atom) (l r : List Block) (a : Block) (σ : Env S) :
    body as (l++a::r) eval σ ↔ body as (l++r) eval σ ∧ ¬a.eval σ := by
  simp only [body,List.forall_mem_append,List.forall_mem_cons]
  exact ⟨fun ⟨p,i,h,j⟩ => ⟨⟨p,i,j⟩,h⟩,fun ⟨⟨p,i,j⟩,h⟩ => ⟨p,i,h,j⟩⟩

theorem scope_extract (n k : Nat) (as : List Atom) (l r : List Block) (a : Block) :
    (Block.mk k as (l++a::r)).scope n ↔ (Block.mk k as (l++r)).scope n ∧ a.scope (k+n) := by
  simp only [scope,List.forall_mem_append,List.forall_mem_cons]
  exact ⟨fun ⟨p,i,h,j⟩ => ⟨⟨p,i,j⟩,h⟩,fun ⟨⟨p,i,j⟩,h⟩ => ⟨p,i,h,j⟩⟩

theorem better_kid {a b : Block} (h : Better a b) (k : Nat) (as : List Atom)
    (l r : List Block) : Better (Block.mk k as (l++a::r)) (Block.mk k as (l++b::r)) := by
  rcases h with h|⟨w,len,lex⟩
  · left
    simp only [weight,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  · right
    refine ⟨by simp [weight,w],by simp [stamp,List.length_flatMap,len],?_⟩
    simp only [stamp,List.length_append,List.length_cons,List.flatMap_append,List.flatMap_cons]
    exact .cons (.cons (.cons (lex_left (lex_left (lex_right lex len _) _) _)))

variable {n k : Nat} {C : Env S → Prop} {as : List Atom} {l r : List Block} {a b : Block}

theorem Tight.shorten (h : Tight n C b) {d : Block} (hd : d.scope n)
    (he : ∀ ρ, C ρ → (d.eval ρ ↔ b.eval ρ)) : b.weight ≤ d.weight :=
  Nat.le_of_not_gt fun lt => h.optimal d hd he (.inl lt)

theorem Tight.kid (h : Tight n C (Block.mk k as (l++a::r))) :
    Tight (k+n) (context C k as (l++r)) a := by
  obtain ⟨s,t⟩ := (scope_extract _ _ _ _ _ _).mp h.valid
  refine ⟨by have := h.nonzero; omega, t,?_,?_,?_⟩
  · apply Classical.byContradiction
    intro bad
    have sh : (Block.mk k as (l++a::r)).weight ≤ (Block.mk k as (l++r)).weight := by
      apply h.shorten s
      intro ρ hρ
      rw [eval_mk,eval_mk]
      constructor
      · rintro ⟨σ,e,hσ⟩
        subst ρ
        exact ⟨σ,rfl,(body_extract _ _ _ _ _).mpr ⟨hσ,fun ha => bad ⟨σ,⟨hρ,hσ⟩,ha⟩⟩⟩
      · rintro ⟨σ,e,hσ⟩
        exact ⟨σ,e,((body_extract _ _ _ _ _).mp hσ).1⟩
    simp only [weight,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at sh
    omega
  · obtain ⟨ρ,hρ,he⟩ := h.yes
    obtain ⟨σ,e,hσ⟩ := eval_mk.mp he
    subst ρ
    obtain ⟨hc,ha⟩ := (body_extract _ _ _ _ _).mp hσ
    exact ⟨σ,⟨hρ,hc⟩,ha⟩
  · intro d hd he hb
    refine h.optimal _ ((scope_extract _ _ _ _ _ d).mpr ⟨s,hd⟩) ?_ (better_kid hb _ _ _ _)
    intro ρ hρ
    rw [eval_mk,eval_mk]
    apply exists_congr
    intro σ
    apply and_congr_right
    intro e
    subst ρ
    rw [body_extract,body_extract]
    exact and_congr_right fun hh => not_congr (he σ ⟨hρ,hh⟩)

theorem Tight.relax {D : Env S → Prop} (h : Tight n C b)
    (imp : ∀ ρ, C ρ → D ρ) : Tight n D b :=
  ⟨h.nonzero,h.valid,by obtain ⟨ρ,hc,e⟩ := h.yes; exact ⟨_,imp ρ hc,e⟩,
    by obtain ⟨ρ,hc,e⟩ := h.no; exact ⟨_,imp ρ hc,e⟩,
    fun d hd he => h.optimal d hd (fun ρ hc => he ρ (imp ρ hc))⟩

theorem Tight.child {cs : List Block} (h : Tight n C (Block.mk k as cs)) (ha : a ∈ cs) :
    Tight (k+n) (fun σ => C (drop k σ) ∧ (∀ t ∈ as, t.eval σ)) a := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ha
  exact h.kid.relax fun _ hc => ⟨hc.1,hc.2.1⟩

end Block
end Rayo
