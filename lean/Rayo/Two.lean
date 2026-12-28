import Rayo.Prenex

/-! Back-and-forth for two successive quantifiers. The exterior case only
needs a subset of the old last-move diagrams. One exterior marker suffices. -/
namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

theorem Same.edge {x y a b : S} (e : x ∈ᵥ y) (f : a ∈ᵥ b) : Same x y a b :=
  ⟨iff_of_false (ne_of_mem e) (ne_of_mem f),iff_of_true e f,
    iff_of_false (cycle e) (cycle f)⟩

def Response (x a y c : S) :=
  Same x a y c ∧ ∀ t, ∃ s, Same x s y t ∧ Same a s c t

theorem respond {x a y c : S} (h : Same x a y c)
    (inside : ∀ t, t ≠ y → t ≠ c → t ∈ᵥ y ∨ t ∈ᵥ c → ∃ s, Same x s y t ∧ Same a s c t) :
    Response x a y c := by
  refine ⟨h,fun t => ?_⟩
  by_cases ty : t = y
  · subst t; exact ⟨x,Same.diag _ _,h.flip⟩
  by_cases tc : t = c
  · subst t; exact ⟨a,h,Same.diag _ _⟩
  by_cases hi : t ∈ᵥ y ∨ t ∈ᵥ c
  · exact inside t ty tc hi
  obtain ⟨s,hs⟩ := fresh [x,a] (fun z => (z = x ∧ y ∈ᵥ t) ∨ (z = a ∧ c ∈ᵥ t))
  obtain ⟨xs,sx,u⟩ := hs x (by simp)
  obtain ⟨as',sa,v⟩ := hs a (by simp)
  refine ⟨s,⟨iff_of_false xs (Ne.symm ty), u.trans ?_, iff_of_false sx (fun e => hi (.inl e))⟩,
    ⟨iff_of_false as' (Ne.symm tc), v.trans ?_, iff_of_false sa (fun e => hi (.inr e))⟩⟩
  · exact ⟨fun e => e.elim And.right (fun ⟨e,z⟩ => (h.1.mp e).symm ▸ z),fun z => .inl ⟨rfl,z⟩⟩
  · exact ⟨fun e => e.elim (fun ⟨e,z⟩ => (h.1.mp e.symm) ▸ z) And.right,
      fun z => .inr ⟨rfl,z⟩⟩

theorem response_member {m n : Nat} {a : S} (ha : a ∈ᵥ num (m+2)) :
    ∃ c, Response (num (m+2)) a (num (n+2)) c := by
  obtain ⟨i,hi,rfl⟩ := as_num ha
  by_cases ht : i = m+1
  · subst i
    refine ⟨num (n+1),respond (Same.edge ha (step _)).flip ?_⟩
    intro t _ ne h
    have htc : t ∈ᵥ num (n+1) := h.elim (fun k => (ins.mp k).resolve_left ne) id
    exact ⟨zero,(Same.edge (mem0 (m+1)) ((ins.mpr (.inr htc)) : t ∈ᵥ num (n+2))).flip,
      (Same.edge (mem0 m) htc).flip⟩
  · refine ⟨zero,respond (Same.edge ha (mem0 (n+1))).flip ?_⟩
    intro t _ ne h
    have hty := h.resolve_right (empty t)
    obtain ⟨j,hj,rfl⟩ := as_num hty
    have hj' : j ≠ 0 := by rintro rfl; exact ne rfl
    exact ⟨num (i+1),(Same.edge (num_mem_iff.mpr (by omega)) hty).flip,
      Same.edge (step _) (num_mem_iff.mpr (show 0 < j by omega))⟩

def Outside (x a : S) := a ≠ x ∧ ¬a ∈ᵥ x

theorem response_out {m n : Nat} {a c : S}
    (ha : Outside (num m) a) (hc : Outside (num n) c)
    (h : num m ∈ᵥ a ↔ num n ∈ᵥ c)
    (pos : ∀ t, t ∈ᵥ num n → ∃ s, s ∈ᵥ num m ∧ (s ∈ᵥ a ↔ t ∈ᵥ c))
    (other : ∀ t, t ∈ᵥ c → Outside (num n) t →
      ∃ s, s ∈ᵥ a ∧ Outside (num m) s ∧ (num m ∈ᵥ s ↔ num n ∈ᵥ t)) :
    Response (num m) a (num n) c := by
  apply respond ⟨iff_of_false ha.1.symm hc.1.symm,h,iff_of_false ha.2 hc.2⟩
  intro t ty _ ht
  by_cases hty : t ∈ᵥ num n
  · obtain ⟨s,hs,e⟩ := pos _ hty
    refine ⟨s,(Same.edge hs hty).flip,?_,?_,e⟩
    · exact iff_of_false (fun eq => ha.2 (eq.symm ▸ hs)) (fun eq => hc.2 (eq.symm ▸ hty))
    · exact iff_of_false (fun z => ha.2 (transitive m z hs)) (fun z => hc.2 (transitive n z hty))
  · have tc := ht.resolve_left hty
    obtain ⟨s,sa,os,e⟩ := other _ tc ⟨ty,hty⟩
    exact ⟨s,⟨iff_of_false os.1.symm (Ne.symm ty),e,iff_of_false os.2 hty⟩,(Same.edge sa tc).flip⟩

theorem outside_of_member {x a : S} {m : Nat} (h : x ∈ᵥ a) (hx : ¬ x ∈ᵥ num m) :
    Outside (num m) a :=
  ⟨fun e => hx (e ▸ h),fun e => hx (transitive m h e)⟩

theorem response_add {m n : Nat} {a d : S} (ha : Outside (num (m+2)) a)
    (hd : ¬d ∈ᵥ num (n+2))
    (he : num (m+2) ∈ᵥ a ↔ d = num (n+2))
    (hw : d ≠ num (n+2) → ∃ s, s ∈ᵥ a ∧ Outside (num (m+2)) s ∧
            (num (m+2) ∈ᵥ s ↔ num (n+2) ∈ᵥ d)) :
    ∃ c, Response (num (m+2)) a (num (n+2)) c := by
  obtain ⟨z,hz⟩ : ∃ z : S, ∀ t, t ∈ᵥ z ↔ (t ∈ᵥ num (n+2) ∧ (zero : S) ∈ᵥ a) := by
    by_cases h : (zero : S) ∈ᵥ a
    · exact ⟨num (n+2),by simp [h]⟩
    · exact ⟨zero,by simp [h,empty]⟩
  have dd : d ∈ᵥ add d z := (insert_iff _ _ _).mpr (.inl rfl)
  refine ⟨add d z,response_out ha (outside_of_member dd hd) ?_ ?_ ?_⟩
  · rw [he, insert_iff, hz]
    simp [ir,eq_comm]
  · intro t ht
    refine ⟨zero,mem0 (m+1),?_⟩
    have ne : t ≠ d := fun e => hd (e ▸ ht)
    rw [insert_iff,hz]
    simp [ne,ht]
  · intro t ht ho
    rcases (insert_iff _ _ _).mp ht with rfl|k
    · exact hw ho.1
    · exact (ho.2 ((hz t).mp k).1).elim

theorem response_external {m n : Nat} {a : S} (ha : Outside (num (m+2)) a) :
    ∃ c, Response (num (m+2)) a (num (n+2)) c := by
  let x : S := num (m+2)
  let y : S := num (n+2)
  by_cases hx : x ∈ᵥ a
  · exact response_add (d := y) ha (ir _) (iff_of_true hx rfl) fun ne => (ne rfl).elim
  by_cases he : ∃ u, u ∈ᵥ a ∧ ¬u ∈ᵥ x
  · obtain ⟨u,hu,ux⟩ := he
    obtain ⟨d,hd⟩ := fresh [y] (fun _ => x ∈ᵥ u)
    obtain ⟨yd,dy,e⟩ := hd y (by simp)
    exact response_add ha dy (iff_of_false hx yd.symm) fun _ =>
      ⟨u,hu,⟨fun k => hx (show num (m+2) ∈ᵥ a from k ▸ hu),ux⟩,e.symm⟩
  have inc : ∀ u, u ∈ᵥ a → u ∈ᵥ x := fun u h => Classical.byContradiction fun z => he ⟨u,h,z⟩
  have na : a ≠ zero := fun e => ha.2 (e.symm ▸ mem0 (S := S) (m+1))
  obtain ⟨v,hv⟩ := ne_iff_mem.mp na
  have missing : ∃ s, s ∈ᵥ x ∧ ¬s ∈ᵥ a := by
    apply Classical.byContradiction
    intro bad
    exact ha.1 (Frame.ext _ _ fun s => ⟨inc s, fun hs =>
      Classical.byContradiction fun z => bad ⟨s,hs,z⟩⟩)
  obtain ⟨w,hw,hwa⟩ := missing
  let c := sing (sing (zero : S))
  have zc : ¬ (zero : S) ∈ᵥ c := by
    intro h
    exact (ne_of_mem (self_s (zero : S))) (smem.mp h)
  have co : Outside y c := by
    refine ⟨(not_single n _).symm,?_⟩
    intro hy
    obtain ⟨i,_,e⟩ := as_num hy
    cases i with
    | zero => exact empty _ (e ▸ (show sing (zero : S) ∈ᵥ c from self_s _))
    | succ i => exact zc (e.symm ▸ mem0 (S := S) i)
  have small : ∀ t, t ∈ᵥ c → t ∈ᵥ y := fun _ h => (smem.mp h).symm ▸ mem1 n
  refine ⟨c,response_out ha co (iff_of_false hx fun h => ir y (small y h)) ?_ ?_⟩
  · intro t _
    by_cases h : t ∈ᵥ c
    · exact ⟨v,inc v hv,iff_of_true hv h⟩
    · exact ⟨w,hw,iff_of_false hwa h⟩
  · exact fun t ht ho => (ho.2 (small t ht)).elim

theorem response (m n : Nat) (a : S) :
    ∃ c, Response (num (m+2)) a (num (n+2)) c := by
  by_cases e : a = num (m+2)
  · subst a
    refine ⟨num (n+2),respond (Same.diag _ _) ?_⟩
    intro t _ _ h
    have hh := (Same.edge (mem0 (S := S) (m+1)) (h.elim id id)).flip
    exact ⟨_,hh,hh⟩
  by_cases h : a ∈ᵥ num (m+2)
  · exact response_member h
  · exact response_external ⟨e,h⟩

theorem play_two (m n : Nat) :
    Game SameEnv [true,false] (fun _ => (num (m+2) : S)) (fun _ => num (n+2)) := by
  intro a
  obtain ⟨c,h,k⟩ := response m n a
  refine ⟨c,fun t => ?_⟩
  obtain ⟨s,hs,hc⟩ := k t
  refine ⟨s,SameEnv.push (SameEnv.push (fun i j => Same.diag _ _) (fun _ => h)) ?_⟩
  intro i
  cases i
  · exact hc
  · exact hs

theorem play_two_dual (m n : Nat) :
    Game SameEnv [false,true] (fun _ => (num (m+2) : S)) (fun _ => num (n+2)) := by
  intro a
  obtain ⟨c,k⟩ := play_two (S := S) n m a
  refine ⟨c,fun t => ?_⟩
  obtain ⟨s,hs⟩ := k t
  exact ⟨s,fun i j => (hs i j).symm⟩

theorem two_bound [Images S] {p : Form} (h : p.q ≤ 2) : Avoids (S := S) p.holds := by
  obtain ⟨bs,t,ht⟩ := Front.exists_front p
  have hl := ht.spec.1
  have cases' : (∀ b ∈ bs, b = true) ∨ (∀ b ∈ bs, b = false) ∨
      bs = [true,false] ∨ bs = [false,true] := by
    have hh : bs.length ≤ 2 := by omega
    match bs with
    | [] => simp
    | [b] => cases b <;> simp
    | [a,b] => cases a <;> cases b <;> simp
    | a::b::c::ds => simp at hh
  rcases cases' with he|ha|rfl|rfl
  · exact ht.all_ex he
  · exact ht.all_all ha
  · exact ht.exclude fun n => ⟨num (n+1+2),ne_of_mem (step _),play_two _ _⟩
  · exact ht.exclude fun n => ⟨num (n+1+2),ne_of_mem (step _),play_two_dual _ _⟩

end Rayo
