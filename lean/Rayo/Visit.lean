import Rayo.Counts

/-! Enumerators in continuation passing style. The consumer can count
objects, serialize them, or read the next proof from a certificate stream.
Failure stops traversal. Coverage does not depend on the consumer. -/
namespace Rayo
abbrev Visit (α δ : Type) := (α → δ → Option δ) → δ → Option δ

namespace Visit
variable {α β δ : Type}

def Covers (v : Visit α δ) (a : α) : Prop :=
  ∀ (f : α → δ → Option δ) (x y : δ), v f x = some y → ∃ i j, f a i = some j

@[inline] def empty : Visit α δ := fun _ x => some x
@[inline] def single (a : α) : Visit α δ := fun f => f a
@[inline] def append (v w : Visit α δ) : Visit α δ := fun f x => (v f x).bind (w f)
@[inline] def bind (v : Visit α δ) (g : α → Visit β δ) : Visit β δ := fun f => v fun a => g a f
@[inline] def map (v : Visit α δ) (g : α → β) : Visit β δ := fun f => v fun a => f (g a)
@[inline] def whereOk (v : Visit α δ) (g : α → Bool) : Visit α δ :=
  fun f => v fun a x => if g a then f a x else some x

theorem single_covers (a : α) : Covers (δ := δ) (single a) a :=
  fun _ x y h => ⟨x,y,h⟩

theorem Covers.left {v w : Visit α δ} {a} (h : Covers v a) : Covers (append v w) a := by
  intro f x y he
  unfold append at he
  cases e : v f x with
  | none => simp [e] at he
  | some z => exact h f x z e

theorem Covers.right {v w : Visit α δ} {a} (h : Covers w a) : Covers (append v w) a := by
  intro f x y he
  unfold append at he
  cases e : v f x with
  | none => simp [e] at he
  | some z => exact h f z y (by simpa [e] using he)

theorem Covers.bind {v : Visit α δ} {g : α → Visit β δ} {a b}
    (h : Covers v a) (hg : Covers (g a) b) : Covers (Visit.bind v g) b := by
  intro f x y he
  obtain ⟨i,j,e⟩ := h (fun c => g c f) x y he
  exact hg f i j e

theorem Covers.map {v : Visit α δ} {a} (h : Covers v a) (g : α → β) :
    Covers (Visit.map v g) (g a) := fun f x y => h (fun c => f (g c)) x y

theorem Covers.whereOk {v : Visit α δ} {g : α → Bool} {a} (h : Covers v a) (hg : g a) :
    Covers (Visit.whereOk v g) a := by
  intro f x y he
  obtain ⟨i,j,e⟩ := h (fun c z => if g c then f c z else some z) x y he
  exact ⟨i,j,by simpa [hg] using e⟩

def ofList (l : List α) : Visit α δ := fun f x => l.foldlM (fun y a => f a y) x

theorem ofList_covers {l : List α} {a} (ha : a ∈ l) : Covers (δ := δ) (ofList l) a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    change Covers (append (single b) (ofList l)) a
    rcases List.mem_cons.mp ha with e|h
    · subst a; exact (single_covers b).left
    · exact (ih h).right

/-- Select exactly k entries from a sorted pool, retaining their order.
The third argument is the number of entries still available. -/
def choose : List α → Nat → Nat → Visit (List α) δ
  | _, 0, _ => single []
  | [], _+1, _ => empty
  | a::xs, k+1, m =>
    fun f x =>
      let q := choose xs k (m-1) (fun l => f (a::l)) x
      if k+1 < m then q.bind (choose xs (k+1) (m-1) f) else q

theorem choose_covers {l pool : List α} (h : l.Sublist pool) :
    Covers (δ := δ) (choose pool l.length pool.length) l := by
  induction h with
  | slnil => exact single_covers []
  | @cons l pool a h ih =>
    cases l with
    | nil => exact single_covers []
    | cons b l =>
      have hl := h.length_le
      simp only [List.length_cons] at hl ⊢
      rw [choose]
      simp only [Nat.add_sub_cancel,ite_eq_left (show l.length+1 < pool.length+1 by omega)]
      exact Covers.right (v := map (choose pool l.length pool.length) (a :: ·)) ih
  | @cons_cons l pool a h ih =>
    rw [List.length_cons,List.length_cons,choose]
    simp only [Nat.add_sub_cancel]
    have t := ih.map (a :: ·)
    by_cases e : l.length+1 < pool.length+1
    · simp only [e,ite_true]
      exact t.left
    · simp only [e,ite_false]
      exact t

end Visit
end Rayo
