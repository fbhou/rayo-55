import Rayo.Checker.Witness
import Rayo.Levels

/-! Grounded instances. A slot map sends de Bruijn indices into a table of
named objects. Assertions introduce arbitrary objects, denials impose a
constraint on *every* possible instantiation. -/
namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]

def Bounded (n : Nat) (f : Env Nat) := ∀ i, f i < n

theorem Bounded.weaken {n m : Nat} {f : Env Nat} (h : Bounded n f) (le : n ≤ m) :
    Bounded m f := fun i => Nat.lt_of_lt_of_le (h i) le

omit [Frame S] in
theorem Bounded.fixed {n : Nat} {f : Env Nat} (h : Bounded n f) {ρ σ : Env S}
    (a : Agree n ρ σ) : ρ ∘ f = σ ∘ f := funext fun i => a _ (h i)

theorem Bounded.extend {n : Nat} {f : Env Nat} (h : Bounded n f) (k : Nat) :
    Bounded (n+k) (Block.extendNames k n f) := by
  intro i
  unfold Block.extendNames takeFrom
  split
  · dsimp;omega
  · have := h (i-k);omega

omit [Frame S] in
theorem Bounded.realize {n k : Nat} {f : Env Nat} {ρ ξ τ : Env S}
    (h : Bounded n f) (e : drop k ξ = ρ ∘ f)
    (a : Agree (n+k) (takeFrom n ρ ξ) τ) :
    τ ∘ Block.extendNames k n f = ξ := by
  funext i
  have bound := h.extend k i
  rw [Function.comp_apply,←a _ bound]
  by_cases hi : i < k
  · simp [Block.extendNames,takeFrom,hi,show ¬n+i<n by omega]
  · have hf := h (i-k)
    have ht := congrFun e (i-k)
    simpa only [Block.extendNames,takeFrom,hi,ite_false,hf,ite_true,drop,
      Function.comp_apply,Nat.sub_add_cancel (Nat.le_of_not_gt hi)] using ht.symm

def assignment (f : Env Nat) (xs : List Nat) : Env Nat :=
  takeFrom xs.length (fun i => xs[i]?.getD 0) f

theorem Bounded.assignment {n : Nat} {f : Env Nat} (h : Bounded n f) {xs : List Nat}
    (hx : ∀ i ∈ xs, i < n) : Bounded n (Checker.assignment f xs) := by
  intro i
  unfold Checker.assignment takeFrom
  split
  · next hi =>
    dsimp only
    rw [List.getElem?_eq_getElem hi]
    exact hx _ (List.getElem_mem hi)
  · exact h _

omit [Frame S] in
theorem drop_assignment (ρ : Env S) (f : Env Nat) (xs : List Nat) :
    drop xs.length (ρ ∘ assignment f xs) = ρ ∘ f :=
  congrArg (ρ ∘ ·) (drop_take xs.length (fun i => xs[i]?.getD 0) f)

structure Goal where
  b : Block
  f : Env Nat

def Goal.eval (g : Goal) (ρ : Env S) := g.b.eval (ρ ∘ g.f)

def Goal.root (b : Block) (x : Nat) : Goal := ⟨b,fun _ => x⟩

def checkedAtom (t : Table) (f : Env Nat) (a : Atom) :=
  t.atBit (if a.eq then .same else .inside) (f a.l) (f a.r)

theorem Table.Ok.checked {ρ : Env S} {t : Table} (h : t.Ok ρ)
    {f a} (e : checkedAtom t f a) : a.eval (ρ ∘ f) := by
  unfold checkedAtom at e
  split at e
  · next eq => simpa [Atom.eval,eq] using h.same e
  · next eq => simpa [Atom.eval,eq] using h.inside e

def addAtom (t : Table) (f : Env Nat) (a : Atom) :=
  if a.eq then t.link .same (f a.l) (f a.r) else t.mark .inside (f a.l) (f a.r)

theorem Table.Ok.addAtom {ρ : Env S} {t : Table} (h : t.Ok ρ)
    {f a} (e : Atom.eval a (ρ ∘ f)) : (Checker.addAtom t f a).Ok ρ := by
  unfold Checker.addAtom
  split
  · next eq =>
    apply h.identify
    simpa [Atom.eval,eq] using e
  · next eq =>
    apply h.mark
    simpa [Atom.eval,eq, Kind.means] using e

def addAtoms (t : Table) (f : Env Nat) (as : List Atom) :=
  as.foldl (fun u a => addAtom u f a) t

theorem Table.Ok.addAtoms {ρ : Env S} {t : Table} (h : t.Ok ρ)
    {f as} (e : ∀ a ∈ as, Atom.eval a (ρ ∘ f)) : (Checker.addAtoms t f as).Ok ρ := by
  induction as generalizing t with
  | nil => exact h
  | cons a as ih =>
    exact ih (h.addAtom (e a (by simp))) fun b hb => e b (by simp [hb])

/-- Denying that the set has a member identifies it with zero. -/
def emptyRule (t : Table) (g : Goal) :=
  match g.b with
  | .mk 1 [⟨0,j+1,false⟩] [] => t.link .same 0 (g.f j)
  | _ => t

theorem Table.Ok.emptyRule {ρ : Env S} {t : Table} (h : t.Ok ρ)
    (hz : ρ 0 = zero) {g : Goal} (e : ¬g.eval ρ) : (Checker.emptyRule t g).Ok ρ := by
  rcases g with ⟨b,f⟩
  simp only [Checker.emptyRule]
  split
  · next j =>
    apply h.identify
    rw [hz,eq_comm]
    apply eq_empty
    intro x hx
    apply e
    exact Block.eval_mk.mpr ⟨push x (ρ ∘ f),rfl,by simpa [Block.body,Atom.eval] using hx⟩
  · exact h

def addEmpty (t : Table) (gs : List Goal) := gs.foldl emptyRule t

theorem Table.Ok.addEmpty {ρ : Env S} {t : Table} (h : t.Ok ρ) (hz : ρ 0 = zero)
    {gs} (e : ∀ g ∈ gs, ¬Goal.eval g ρ) : (Checker.addEmpty t gs).Ok ρ := by
  induction gs generalizing t with
  | nil => exact h
  | cons g gs ih => exact ih (h.emptyRule hz (e g (by simp))) fun b hb => e b (by simp [hb])

def World.allocate (w : World) (k : Nat) : World :=
  ⟨{w.info with size := w.n+k},
    loop (fun t i => t.mark .same (w.n+i) (w.n+i)) k w.tab⟩

theorem World.Ok.allocate {ρ : Env S} {w : World} (h : w.Ok ρ) (k : Nat) :
    (w.allocate k).Ok ρ :=
  ⟨⟨h.1.empty,h.1.unit,h.1.pred,h.1.limit,h.1.lists⟩,h.2.loop fun _ _ hv _ => hv.mark rfl⟩

structure State where
  w : World
  denied : List Goal

def State.Holds (s : State) (ρ : Env S) :=
  s.w.Stable ρ ∧ ∀ g ∈ s.denied, Bounded s.w.n g.f ∧ ¬g.eval ρ

def State.Real (S : Type u) [Frame S] (s : State) := ∃ ρ : Env S, s.Holds ρ

def State.withWorld (s : State) (v : World) : State := ⟨v,s.denied⟩

theorem State.Holds.transport {s : State} {ρ σ : Env S} {v : World} (h : s.Holds ρ)
    (le : s.w.n ≤ v.n) (a : Agree s.w.n ρ σ) (hv : v.Stable σ) :
    (s.withWorld v).Holds σ := by
  refine ⟨hv,fun g hg => ?_⟩
  obtain ⟨b,ng⟩ := h.2 g hg
  exact ⟨b.weaken le,fun he => ng (by unfold Goal.eval at *; rwa [b.fixed a])⟩

theorem State.Real.extend {s : State} {v : World} (h : State.Real S s) (hv : World.StableExt S s.w v) :
    State.Real S (s.withWorld v) := by
  obtain ⟨ρ,hr⟩ := h
  obtain ⟨σ,a,hv'⟩ := hv.2 ρ hr.1
  exact ⟨σ,hr.transport hv.1 a hv'⟩

def State.affirm (s : State) (g : Goal) : State :=
  let k := g.b.vars
  let r := Block.extendNames k s.w.n g.f
  let t := s.w.allocate k
  let kids := g.b.kids.map fun b => Goal.mk b r
  let db := addEmpty (addAtoms t.tab r g.b.atoms) kids
  ⟨{t with tab := db}, kids ++ s.denied⟩

theorem State.Holds.affirm {s : State} {ρ : Env S} (h : s.Holds ρ) {g : Goal}
    (bd : Bounded s.w.n g.f) (he : g.eval ρ) : State.Real S (s.affirm g) := by
  rcases g with ⟨⟨k,as,cs⟩,f⟩
  obtain ⟨ξ,e,hξ⟩ := Block.eval_mk.mp he
  let u := Block.extendNames k s.w.n f
  let σ := takeFrom s.w.n ρ ξ
  have ag : Agree s.w.n ρ σ := by
    intro j hj
    simp [σ,takeFrom,hj]
  have yes (τ : Env S) (a : Agree (s.w.n+k) σ τ) :
      ∀ b ∈ (cs.map fun c => Goal.mk c u), ¬Goal.eval b τ := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    change ¬Block.eval c (τ ∘ Block.extendNames k s.w.n f)
    rw [bd.realize e a]
    exact hξ.2 c hc
  refine ⟨σ,?_,?_⟩
  · intro τ a
    have old := h.1 τ (ag.chain (a.weaken (show s.w.n ≤ s.w.n+k by omega)))
    have ht := old.allocate k
    refine ⟨ht.1,?_⟩
    apply Table.Ok.addEmpty _ old.1.empty (yes τ a)
    apply ht.2.addAtoms
    intro b hb
    change b.eval (τ ∘ Block.extendNames k s.w.n f)
    rw [bd.realize e a]
    exact hξ.1 _ hb
  · intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · have ng := yes σ (agree_refl _ _) g hg
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hg
      exact ⟨bd.extend k,ng⟩
    · obtain ⟨bv,ng⟩ := h.2 _ hg
      exact ⟨bv.weaken (show s.w.n ≤ s.w.n+k by omega),
        fun hp => ng (by unfold Goal.eval at hp ⊢; rwa [bv.fixed ag])⟩

end Rayo.Checker
