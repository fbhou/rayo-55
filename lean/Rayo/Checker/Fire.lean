import Rayo.Checker.Goal

namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] {ρ σ : Env S} {s : State} {i j : Nat}

def Conseq (S : Type u) [Frame S] (s : State) (out : List State) :=
  State.Real S s → ∃ t ∈ out, State.Real S t

theorem Conseq.single {w} (h : World.StableExt S s.w w) :
    Conseq S s [s.withWorld w] := fun hs => ⟨_,by simp,hs.extend h⟩

theorem Conseq.contra {out} (h : s.w.clash) : Conseq S s out :=
  fun ⟨_,hs⟩ => (hs.1.ok.no_clash h).elim

def State.refresh (s : State) : State := s.withWorld s.w.refresh

theorem State.Real.refresh (h : State.Real S s) : State.Real S s.refresh :=
  h.extend (World.refresh_ext S _)

/-- Supply witnesses for a forbidden existential block. If all the positive
atoms hold, at least one of its negated children has to be true. -/
def ready (t : Table) (n : Nat) (g : Goal) (xs : List Nat) : Bool :=
  xs.length == g.b.vars && xs.all (· < n) &&
    g.b.atoms.all (checkedAtom t (assignment g.f xs))

def fire (s : State) (g : Goal) (xs : List Nat) : List State :=
  let f := assignment g.f xs
  g.b.kids.map fun b => s.affirm ⟨b,f⟩

theorem fire_ok {g xs} (hg : g ∈ s.denied) (ha : ready s.w.tab s.w.n g xs) :
    Conseq S s (fire s g xs) := by
  rintro ⟨ρ,h⟩
  rcases g with ⟨⟨k,as,cs⟩,f⟩
  simp only [ready,Block.vars,Block.atoms,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq] at ha
  obtain ⟨⟨rfl,bounds⟩,atoms⟩ := ha
  obtain ⟨bd,ng⟩ := h.2 _ hg
  let u := assignment f xs
  have step : ∃ b ∈ cs, b.eval (ρ ∘ u) := by
    apply Classical.byContradiction
    intro hn
    apply ng
    exact Block.eval_mk.mpr ⟨ρ ∘ u,drop_assignment _ _ _,
      fun a ha => h.1.ok.2.checked (atoms a ha),fun b hb hp => hn ⟨b,hb,hp⟩⟩
  obtain ⟨b,hb,e⟩ := step
  exact ⟨s.affirm ⟨b,u⟩, List.mem_map.mpr ⟨b,hb,rfl⟩, h.affirm (bd.assignment bounds) e⟩

def separateEq (s : State) (i j : Nat) : List State :=
  [s.withWorld (s.w.same i j),s.withWorld (s.w.diff i j)]

theorem separateEq_ok (hi : i < s.w.n) (hj : j < s.w.n) :
    Conseq S s (separateEq s i j) := by
  rintro ⟨ρ,h⟩
  by_cases e : ρ i = ρ j
  · exact ⟨_,List.mem_cons_self,ρ,h.transport (Nat.le_refl _) (agree_refl _ _) (h.1.same hi hj e)⟩
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,ρ,
      h.transport (Nat.le_refl _) (agree_refl _ _) (h.1.diff hi hj e)⟩

def separateMem (s : State) (i j : Nat) : List State :=
  [s.withWorld (s.w.mark .inside i j),s.withWorld (s.w.mark .out i j)]

theorem separateMem_ok (hi : i < s.w.n) (hj : j < s.w.n) :
    Conseq S s (separateMem s i j) := by
  rintro ⟨ρ,h⟩
  by_cases e : mem (ρ i) (ρ j)
  · exact ⟨_,List.mem_cons_self,ρ,h.transport (Nat.le_refl _) (agree_refl _ _) (h.1.mark hi hj e)⟩
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,ρ,
      h.transport (Nat.le_refl _) (agree_refl _ _) (h.1.mark hi hj e)⟩

def World.memberOf (w : World) (i : Nat) := w.grow.mark .inside w.n i

theorem World.Stable.memberOf {w : World} {x : S} (h : w.Stable ρ)
    (hi : i < w.n) (m : mem x (ρ i)) :
    (w.memberOf i).Stable (extend ρ w.n x) := by
  apply (h.grow_free x).mark (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hi)
  simpa [Kind.means,extend,show i ≠ w.n by omega] using m

def splitEmpty (s : State) (i : Nat) : List State :=
  [s.withWorld (s.w.same i 0),s.withWorld ((s.w.diff i 0).memberOf i)]

theorem splitEmpty_ok (hi : i < s.w.n) : Conseq S s (splitEmpty s i) := by
  rintro ⟨ρ,h⟩
  have hz : 0 < s.w.n := by omega
  by_cases e : ρ i = ρ 0
  · exact ⟨_,List.mem_cons_self,ρ,h.transport (Nat.le_refl _) (agree_refl _ _) (h.1.same hi hz e)⟩
  · have nz : ρ i ≠ zero := h.1.ok.1.empty ▸ e
    obtain ⟨x,hx⟩ := ne_iff_mem.mp nz
    have t := (h.1.diff hi hz e).memberOf hi hx
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,_,h.transport (Nat.le_succ _)
      (extend_spec _ _ _) t⟩

def splitSmall (s : State) (i : Nat) : List State :=
  [s.withWorld (s.w.same i 0),s.withWorld (s.w.same i 1),
    s.withWorld ((s.w.memberOf i).memberOf s.w.n)]

theorem long_chain {x : S} (nz : x ≠ zero) (ne : x ≠ sing zero) :
    ∃ y z, mem y x ∧ mem z y := by
  apply Classical.byContradiction
  intro bad
  have all (y) (hy : mem y x) : y = zero := eq_empty fun z hz => bad ⟨y,z,hy,hz⟩
  obtain ⟨y,hy⟩ := ne_iff_mem.mp nz
  apply ne
  apply Frame.ext
  intro z
  rw [smem]
  exact ⟨all z,fun h => (h.trans (all y hy).symm).symm ▸ hy⟩

theorem splitSmall_ok (hi : i < s.w.n) (h1 : 1 < s.w.n) :
    Conseq S s (splitSmall s i) := by
  rintro ⟨ρ,h⟩
  by_cases e : ρ i = ρ 0
  · exact ⟨_,List.mem_cons_self,ρ,h.transport (Nat.le_refl _) (agree_refl _ _)
      (h.1.same hi (by omega) e)⟩
  by_cases e' : ρ i = ρ 1
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,ρ,h.transport (Nat.le_refl _)
      (agree_refl _ _) (h.1.same hi h1 e')⟩
  rw [h.1.ok.1.empty] at e
  rw [h.1.ok.1.unit] at e'
  obtain ⟨y,z,hx,hy⟩ := long_chain e e'
  have t := h.1.memberOf hi hx
  have hm : mem z (extend ρ s.w.n y s.w.n) := by simpa [extend] using hy
  have u := t.memberOf (i := s.w.n) (Nat.lt_succ_self _) hm
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),_,
    h.transport (show s.w.n ≤ s.w.n+1+1 by omega)
      ((extend_spec _ _ _).chain ((extend_spec _ (s.w.n+1) _).weaken (Nat.le_succ _))) u⟩

def covered (t : Table) : List Nat → Mask
  | [] => 0
  | a::as => t.get .same a ||| covered t as

theorem covered_ok {t : Table} {xs : List Nat} (h : t.Ok ρ) (e : has (covered t xs) i) :
    ∃ u ∈ xs, ρ i = ρ u := by
  induction xs with
  | nil => simp [covered] at e
  | cons a xs ih =>
    rcases bit_or.mp e with v|v
    · exact ⟨a,by simp,(h.same v).symm⟩
    · obtain ⟨u,hu,he⟩ := ih v
      exact ⟨u,by simp [hu],he⟩

def finiteOK (w : World) (i j : Nat) (xs : List Nat) : Bool :=
  i < w.n && j < w.n && xs.all (· < w.n) && w.tab.atBit .inside j i &&
    w.info.lists.any fun l =>
      l.covers == 0 && w.tab.atBit .same i l.name && subset l.entries (covered w.tab xs)

def splitFinite (s : State) (j : Nat) (xs : List Nat) :=
  xs.map fun k => s.withWorld (s.w.same j k)

theorem finite_ok {xs} (hf : finiteOK s.w i j xs) : Conseq S s (splitFinite s j xs) := by
  rintro ⟨ρ,h⟩
  obtain ⟨a,b⟩ := h.1.ok
  simp only [finiteOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨_,hj⟩,bounds⟩,m⟩,l,hl,⟨hc,he⟩,hs⟩ := hf
  have mem := b.inside m
  rw [b.same he] at mem
  rcases a.lists l hl _ mem with ⟨u,hu,e⟩|⟨u,hu,_⟩
  · obtain ⟨v,hv,uv⟩ := covered_ok b (subset_iff.mp hs _ hu)
    exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,ρ,h.transport (Nat.le_refl _) (agree_refl _ _)
      (h.1.same hj (bounds _ hv) (e.trans uv))⟩
  · simp [hc] at hu

end Rayo.Checker
