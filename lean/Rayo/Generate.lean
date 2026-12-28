import Rayo.Shapes

/-! A single enumeration for all remaining quantifier counts.
     Four pruning points have separate semantic obligations. -/
namespace Rayo
open Rayo55 Rayo55.Frame
universe u

structure Rules where
  layout : Shape → Bool := fun _ => true
  enter : Nat → Nat → List Atom → List Atom → Bool := fun _ _ _ _ => true
  adjacent : Block → Block → Bool := fun _ _ => true
  finish : Nat → List Atom → Block → Bool := fun _ _ _ => true
  keep : Block → Bool := fun _ => true

def Below [Frame S] (C : Env S → Prop) (ps : List Atom) :=
  ∀ ρ, C ρ → ∀ a ∈ ps, a.eval ρ

def inherited (k : Nat) (ps : List Atom) : List Atom := ps.map (·.rename (· + k))

open Block

structure Sound (S : Type u) [Frame S] (R : Rules) : Prop where
  layout : ∀ {b}, Root S b → b.weight ≤ 57 → R.layout b.shape
  enter : ∀ {n k C as cs ps}, Tight n C (.mk k as cs) → Below (S := S) C ps →
    R.enter n k (inherited k ps) as
  adjacent : ∀ {n k C as l a b r}, Tight (S := S) n C (.mk k as (l++a::b::r)) →
    R.adjacent a b
  finish : ∀ {n b C ps}, Tight n C b → Below (S := S) C ps → R.finish n ps b
  keep : ∀ {b}, Root S b → b.weight ≤ 57 → R.keep b

namespace Rules
variable {δ : Type} {S : Type u} [Frame S] {R : Rules}

def ordered (R : Rules) (b : Block) : List Block → Bool
  | [] => true
  | c::_ => R.adjacent b c

def seq (R : Rules) (ps : List Atom) :
    List (List Atom → Visit Block δ) → Visit (List Block) δ
  | [] => Visit.single []
  | h::t => Visit.bind (h ps) fun b =>
    Visit.map (Visit.whereOk (seq R ps t) (R.ordered b)) (b :: ·)

def plan (R : Rules) (n : Nat) : Shape → List Atom → Visit Block δ
  | .node k h cs =>
    let options := pool n k
    let ls := Visit.choose options h options.length
    let kids := cs.map (R.plan (k+n))
    fun ps =>
      let anc := inherited k ps
      Visit.bind (Visit.whereOk ls (R.enter n k anc)) fun as =>
        Visit.whereOk (Visit.map (R.seq (as++anc) kids) (Block.mk k as)) (R.finish n ps)

def visit (R : Rules) (s : Shape) : Visit Block δ :=
  if R.layout s then Visit.whereOk (R.plan 1 s []) R.keep else Visit.empty

def check (R : Rules) (ss : List Shape) : Visit Block δ :=
  Visit.bind (Visit.ofList ss) R.visit

theorem seq_covers {ps} {cs : List Block} {run : Block → List Atom → Visit Block δ}
    (h : ∀ c ∈ cs, Visit.Covers (run c ps) c)
    (ord : ∀ l a b r, cs = l++a::b::r → R.adjacent a b) :
    Visit.Covers (R.seq ps (cs.map run)) cs := by
  induction cs with
  | nil => exact Visit.single_covers _
  | cons c cs ih =>
    rw [List.map_cons,seq]
    apply Visit.Covers.bind (h c (by simp))
    have tail := ih (fun a ha => h a (by simp [ha])) (by
      intro l a b r e
      exact ord (c::l) a b r (by rw [e];rfl))
    have ho : R.ordered c cs := by
      cases cs with
      | nil => rfl
      | cons b r => exact ord [] c b r rfl
    exact (tail.whereOk ho).map (c :: ·)

theorem plan_covers (sound : Sound S R) {b : Block} {n : Nat} {C : Env S → Prop} {ps}
    (h : Tight n C b) (hc : Below C ps) (bound : n+b.quant ≤ 16) :
    Visit.Covers (δ := δ) (R.plan n b.shape ps) b := by
  induction b using treeInd generalizing n C ps with
  | node k as cs ih =>
    rw [quant] at bound
    rw [Block.shape,plan]
    have hp := h.pooled (by omega)
    have ha := (Visit.choose_covers (δ := δ) hp).whereOk (sound.enter h hc)
    apply Visit.Covers.bind ha
    apply Visit.Covers.whereOk _ (sound.finish h hc)
    simp only [List.map_map,Function.comp_def]
    apply Visit.Covers.map (g := Block.mk k as)
    apply seq_covers
    · intro c hcm
      have hq : c.quant ≤ (cs.map Block.quant).sum := by
        obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hcm
        simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
        omega
      apply ih c hcm (h.child hcm) _ (by omega)
      intro ρ hρ a he
      rcases List.mem_append.mp he with hmem|hmem
      · exact hρ.2 a hmem
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hmem
        exact hc _ hρ.1 x hx
    · rintro l a b r rfl
      exact sound.adjacent h

theorem visit_covers [Images S] (sound : Sound S R) {b : Block}
    (h : Root S b) (w : b.weight ≤ 57) :
    Visit.Covers (δ := δ) (R.visit b.shape) b := by
  rw [visit,ite_eq_left (sound.layout h w)]
  apply Visit.Covers.whereOk _ (sound.keep h w)
  have := (h.budget w).2.1
  exact plan_covers sound h.1 (by simp [Below]) (by omega)

theorem covers [Images S] (sound : Sound S R) {b : Block}
    (h : Root S b) (w : b.weight ≤ 57) :
    Visit.Covers (δ := δ) (R.check Shape.schedule) b :=
  (Visit.ofList_covers (Shape.schedule_complete h w)).bind (visit_covers sound h w)

theorem lower [Images S] (sound : Sound S R) (verify : Block → δ → Option δ)
    (valid : ∀ b i j, verify b i = some j → Avoids (S := S) b.holds)
    (passed : ∃ i j, R.check Shape.schedule verify i = some j) :
    Lower S 54 := by
  apply reduce_root
  intro b h w
  obtain ⟨i,j,he⟩ := passed
  obtain ⟨x,y,hy⟩ := covers sound h w verify i j he
  exact h.2.2 (valid b x y hy)

def Tested (S : Type u) [Frame S] (_R : Rules) (ss : List Shape) : Prop :=
  ∀ b, Root S b → b.weight ≤ 57 → b.shape ∈ ss → False

theorem tested [Images S] (sound : Sound S R) (ss : List Shape)
    (verify : Block → δ → Option δ)
    (valid : ∀ b i j, verify b i = some j → Avoids (S := S) b.holds)
    (passed : ∃ i j, R.check ss verify i = some j) : Tested S R ss := by
  intro b h w hs
  obtain ⟨i,j,he⟩ := passed
  obtain ⟨x,y,hy⟩ := ((Visit.ofList_covers hs).bind (visit_covers sound h w)) verify i j he
  exact h.2.2 (valid b x y hy)

theorem lower_of_tested [Images S] (h : Tested S R Shape.schedule) : Lower S 54 := by
  apply reduce_root
  exact fun b hb w => h b hb w (Shape.schedule_complete hb w)

end Rules
end Rayo
