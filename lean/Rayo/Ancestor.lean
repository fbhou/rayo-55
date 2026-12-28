import Rayo.Generate

namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

namespace Ancestor
/-- Only the equalities are used in choosing the representative of a vertex. -/
def rep : List Atom → Nat → Nat
  | [] => id
  | a::as =>
    let r := rep as
    if a.eq then
      let l := r a.l
      let v := r a.r
      fun i => let j := r i; if j = l then v else j
    else r

theorem rep_ok {as : List Atom} {ρ : Env S}
    (h : ∀ a ∈ as, a.eq → a.eval ρ) : ∀ i, ρ (rep as i) = ρ i := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih =>
    have t := ih fun b hb => h b (by simp [hb])
    intro i
    cases he : a.eq
    · simpa [rep,he] using t i
    · have e := h a (by simp) he
      simp only [Atom.eval,he,ite_true] at e
      simp only [rep,he,ite_true]
      split
      · next z => exact (t _).trans (e.symm.trans (((t _).symm.trans (congrArg ρ z.symm)).trans (t _)))
      · exact t _

def coincides (f : Nat → Nat) (a b : Atom) : Bool :=
  !b.eq && f a.l == f b.l && f a.r == f b.r

def needed (f : Nat → Nat) (ps : List Atom) : List Atom → Bool
  | [] => true
  | a::as =>
    (if a.eq then
       let r := rep (ps++as)
       r a.l != r a.r
     else !(ps.any (coincides f a) || as.any (coincides f a))) &&
    needed f (a::ps) as

theorem necessary {ps as : List Atom}
    (w : ∀ l a r, as = l++a::r → ∃ ρ : Env S,
       (∀ b ∈ ps, b.eval ρ) ∧ (∀ b ∈ l++r, b.eval ρ) ∧ ¬a.eval ρ) :
    needed (rep (as++ps)) ps as := by
  let f := rep (as++ps)
  suffices go : ∀ l t, as = l++t → needed f (l.reverse++ps) t from go [] as rfl
  intro l t
  induction t generalizing l with
  | nil => intro _;rfl
  | cons a t ih =>
    intro e
    obtain ⟨ρ,hp,hr,hn⟩ := w l a t e
    have hc : ∀ b ∈ (l.reverse++ps)++t, b.eval ρ := by
      simpa only [List.forall_mem_append,List.mem_reverse] using
        And.intro (And.intro (fun b hb => hr b (List.mem_append.mpr (.inl hb))) hp)
          (fun b hb => hr b (List.mem_append.mpr (.inr hb)))
    rw [needed,Bool.and_eq_true]
    refine ⟨?_,?_⟩
    · split
      · next eq =>
        have hrep := rep_ok (as := (l.reverse++ps)++t) (ρ := ρ) fun b hb _ => hc _ hb
        apply bne_iff_ne.mpr
        intro h
        apply hn
        simp only [Atom.eval,eq,ite_true]
        exact (hrep _).symm.trans ((congrArg ρ h).trans (hrep _))
      · next neq =>
        have mark : ∀ i, ρ (f i) = ρ i := by
          apply rep_ok
          intro b hb hq
          rw [e] at hb
          simp only [List.mem_append,List.mem_cons] at hb
          rcases hb with (h|rfl|h)|h
          · exact hr _ (by simp [h])
          · exact (neq hq).elim
          · exact hr _ (by simp [h])
          · exact hp _ h
        simp only [←List.any_append,Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨b,hb,hm⟩ := List.any_eq_true.mp h
        have eb := hc _ hb
        simp [coincides] at hm
        obtain ⟨⟨eq,lhs⟩,rhs⟩ := hm
        have l' := (mark _).symm.trans ((congrArg ρ lhs).trans (mark _))
        have r' := (mark _).symm.trans ((congrArg ρ rhs).trans (mark _))
        exact hn (by simpa [Atom.eval,eq,neq,l',r'] using eb)
    · have tt := ih (l++[a]) (by simp [e])
      simpa using tt

def strip (f : Nat → Nat) (xs : List Atom) :=
  xs.filterMap fun a => if a.eq then none else some (a.rename f)

/-- Kahn elimination. Only rejection needs justification. -/
def peel : Nat → List Atom → Bool
  | 0, es => es.isEmpty
  | k+1, es => if es.isEmpty then true else
      let t := es.filter fun a => es.any (fun b => b.r == a.l)
      if t.length == es.length then false else peel k t

theorem peel_ok {k : Nat} {es : List Atom} {ρ : Env S}
    (h : ∀ a ∈ es, ρ a.l ∈ᵥ ρ a.r) (b : es.length ≤ k) : peel k es := by
  induction k generalizing es with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (show es.length = 0 by omega)
    subst es;rfl
  | succ k ih =>
    rw [peel]
    split
    · rfl
    · next hn =>
      have start : ∃ a, a ∈ es := by cases es <;> simp_all
      obtain ⟨a,ha⟩ := start
      let P (u : S) := ∃ e ∈ es, ρ e.l = u
      obtain ⟨_,⟨z,hz,rfl⟩,minz⟩ := minimal P (ρ a.l) ⟨a,ha,rfl⟩
      let test : Atom → Bool := fun a => es.any (fun b => b.r == a.l)
      have fail : test z = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp he
        have m := h y hy
        rw [beq_iff_eq.mp eq] at m
        exact minz _ (.single m) ⟨y,hy,rfl⟩
      have lt : (es.filter test).length < es.length := by
        obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hz
        rw [e,List.filter_append,List.filter_cons]
        rw [ite_eq_right (by rw [fail];decide)]
        have := List.length_filter_le test l
        have := List.length_filter_le test r
        simp only [List.length_append,List.length_cons]
        omega
      dsimp only
      split
      · next e => exact ((Nat.ne_of_lt lt) (beq_iff_eq.mp e)).elim
      exact ih (es := es.filter test) (fun a ha => h a (List.mem_filter.mp ha).1) (by omega)

def check (_n _k : Nat) (ps as : List Atom) : Bool :=
  let xs := as ++ ps
  let r := rep xs
  let es := strip r xs
  needed r ps as && peel es.length es

open Block

theorem check_complete {n k as cs ps} {C : Env S → Prop} (h : Tight n C (.mk k as cs))
    (ctx : Below C ps) : check n k (inherited k ps) as := by
  have prior (σ : Env S) (hc : C (drop k σ)) : ∀ a ∈ inherited k ps, a.eval σ := by
    intro a he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    exact ctx _ hc _ hb
  simp only [check,Bool.and_eq_true]
  constructor
  · apply necessary (S := S)
    rintro l a r rfl
    obtain ⟨σ,hc,hs,hn⟩ := h.essential
    exact ⟨σ,prior σ hc,hs.1,hn⟩
  · obtain ⟨σ,hc,hs⟩ := h.force
    have he : ∀ a ∈ as ++ inherited k ps, a.eval σ :=
      List.forall_mem_append.mpr ⟨hs.1,prior σ hc⟩
    have mark := rep_ok (ρ := σ) (as := as ++ inherited k ps) fun a ha _ => he _ ha
    apply peel_ok (ρ := σ) _ (Nat.le_refl _)
    intro a ha
    obtain ⟨b,hb,e⟩ := List.mem_filterMap.mp ha
    split at e
    · contradiction
    · next neq =>
      have eq := Option.some.inj e
      subst a
      simpa [Atom.rename,mark,Atom.eval,neq] using he _ hb

end Ancestor
end Rayo
