import Rayo.Checker.References

/-! Witness lemmas shared by the small residual list. -/
namespace Rayo.Examples
open Rayo55 Rayo55.Frame Checker
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

theorem high (z x y : S) :
    ∃ b, Contained z b ∧ b ≠ x ∧ b ≠ y ∧ ¬b ∈ᵥ x ∧ ¬b ∈ᵥ y ∧
      (x ∈ᵥ b ↔ x ∈ᵥ z) ∧ (y ∈ᵥ b ↔ y ∈ᵥ z) := by
  let t := pair x y
  let b := add t z
  have tb : t ∈ᵥ b := (insert_iff _ _ _).mpr (.inl rfl)
  have xt : x ∈ᵥ t := fst_p _ _
  have yt : y ∈ᵥ t := snd_p _ _
  exact ⟨b,fun _ h => (insert_iff _ _ _).mpr (.inr h),
    (path_ne (.tail (.single xt) tb)).symm,(path_ne (.tail (.single yt) tb)).symm,
    no_three xt tb,no_three yt tb,by simp [b,insert_iff,ne_of_mem xt],
    by simp [b,insert_iff,ne_of_mem yt]⟩

theorem filter_none {b : S} (P : S → Prop) (h : ¬∃ c, c ∈ᵥ b ∧ ¬P c) :
    ∀ c, c ∈ᵥ b → P c :=
  fun c hc => Classical.byContradiction fun hn => h ⟨c,hc,hn⟩

theorem singleton_or_empty {a b : S} (h : ∀ c, c ∈ᵥ b → c = a) :
    b = zero ∨ b = sing a := by
  by_cases e : b = zero
  · exact .inl e
  obtain ⟨c,hc⟩ := ne_iff_mem.mp e
  right
  apply Frame.ext
  intro t
  rw [smem]
  exact ⟨h t,fun ht => (ht.trans (h c hc).symm).symm ▸ hc⟩

theorem h2zero : (sing (sing (zero : S))) ≠ zero :=
  ne_iff_mem.mpr ⟨_,self_s _⟩
theorem one_ne : sing (zero : S) ≠ zero := (apart _).symm
theorem not_02 : ¬ (zero : S) ∈ᵥ sing (sing zero) := fun h => one_ne (smem.mp h).symm

def Gap (x : S) := ∃ d, Contained d x ∧ d ≠ x ∧ ¬ d ∈ᵥ x

theorem gap_num (n : Nat) : Gap (num (n+2) : S) := by
  refine ⟨sing (sing zero),fun t ht => (smem.mp ht).symm ▸ mem1 n,(not_single n _).symm,?_⟩
  intro h
  obtain ⟨i,_,e⟩ := as_num h
  cases i with
  | zero => exact h2zero e
  | succ i =>
    have m := mem0 (S := S) i
    rw [←e] at m
    exact not_02 m

theorem gap_two : Gap (sing (sing (zero : S))) :=
  ⟨zero,fun t ht => (empty t ht).elim,h2zero.symm,not_02⟩

theorem num_max {p : S → Prop} (n : Nat) (h : ∃ t, t ∈ᵥ num n ∧ p t) :
    ∃ b, b ∈ᵥ num n ∧ p b ∧ ∀ c, c ∈ᵥ num n → p c → ¬b ∈ᵥ c := by
  induction n with
  | zero => obtain ⟨t,ht,_⟩ := h; exact (empty t ht).elim
  | succ n ih =>
    by_cases e : p (num n)
    · refine ⟨_,step _,e,?_⟩
      intro c hc _ hbc
      exact ir _ (transitive n hbc ((ins.mp hc).resolve_left fun g => by
        rw [g] at hbc;exact ir _ hbc))
    · obtain ⟨t,ht,hp⟩ := h
      have hh {c} (hc : c ∈ᵥ num (n+1)) (pc : p c) : c ∈ᵥ num n :=
        (ins.mp hc).resolve_left fun q => e (q ▸ pc)
      obtain ⟨b,hb,pb,f⟩ := ih ⟨t,hh ht hp,hp⟩
      exact ⟨b,ins.mpr (.inr hb),pb,fun c hc pc => f c (hh hc pc) pc⟩

theorem last_or_outside {a : S} (n : Nat) (h : a ≠ zero) :
    ∃ b, b ∈ᵥ a ∧ ∀ c, c ∈ᵥ a → b ∈ᵥ c → ¬b ∈ᵥ num n := by
  by_cases e : ∃ b, b ∈ᵥ a ∧ ¬b ∈ᵥ num n
  · obtain ⟨b,hb,nb⟩ := e
    exact ⟨b,hb,fun _ _ _ => nb⟩
  have sub : Contained a (num n) := filter_none _ e
  obtain ⟨t,ht⟩ := ne_iff_mem.mp h
  obtain ⟨b,_,hb,f⟩ := num_max (p := fun b => b ∈ᵥ a) n ⟨t,sub t ht,ht⟩
  exact ⟨b,hb,fun c hc bc => (f c (sub c hc) hc bc).elim⟩

theorem first_in {a : S} (n : Nat) (h : ∃ t, t ∈ᵥ a ∧ t ∈ᵥ num n) :
    ∃ b, b ∈ᵥ a ∧ b ∈ᵥ num n ∧ Disjoint b a := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨b,⟨ha,hb⟩,f⟩ := minimal (fun b => b ∈ᵥ a ∧ b ∈ᵥ num n) t ht
  exact ⟨b,ha,hb,fun z hz za => f z (.single hz) ⟨za,transitive n hz hb⟩⟩

theorem pair_bound (x b : S) :
    b ∈ᵥ pair zero (sing x) ∨ ∃ c, c ∈ᵥ b ∧ c ≠ x := by
  by_cases h : ∃ c, c ∈ᵥ b ∧ c ≠ x
  · exact .inr h
  · exact .inl (pmem.mpr (singleton_or_empty (filter_none _ h)))

theorem pair_distinct (x : S) : pair zero (sing x) ≠ x := by
  intro e
  have hx := snd_p (zero : S) (sing x)
  rw [e] at hx
  exact cycle (self_s x) hx

theorem upward (x : S) : ∃ a, x ∈ᵥ a ∧
    ∀ b, b ∈ᵥ a → ∃ c, c ∈ᵥ a ∧ b ∈ᵥ c ∧ x ∈ᵥ c := by
  let f := fun b => pair b x
  exact ⟨orbit x f,start_in _ _,fun _ hb => ⟨_,next_in hb,fst_p _ _,snd_p _ _⟩⟩

theorem containing (x : S) :
    ∃ a, ¬x ∈ᵥ a ∧ sing x ∈ᵥ a ∧
      ∀ b, b ∈ᵥ a → x ∈ᵥ b ∧ pair b x ∈ᵥ a := by
  let f := fun b => pair b x
  let a := orbit (sing x) f
  have v (b : S) (hb : b ∈ᵥ a) : x ∈ᵥ b := by
    rcases in_orbit hb with e|⟨d,e⟩
    · rw [e];exact self_s _
    · rw [e];exact snd_p _ _
  exact ⟨a,fun hx => ir x (v x hx),start_in _ _,fun b hb => ⟨v b hb,next_in hb⟩⟩

theorem tower_zero (S : Type u) [Frame S] :
    ∃ a : S, sing (sing zero) ∈ᵥ a ∧
      ∀ b, b ∈ᵥ a → ¬zero ∈ᵥ b ∧ sing b ∈ᵥ a := by
  let a : S := orbit (sing (sing zero)) sing
  have ne (t : S) (h : t ∈ᵥ a) : t ≠ zero := by
    rcases in_orbit h with e|⟨y,e⟩
    · rw [e];exact h2zero
    · rw [e];exact ne_iff_mem.mpr ⟨_,self_s _⟩
  refine ⟨a,start_in _ _,fun b hb => ⟨?_,next_in hb⟩⟩
  obtain ⟨i,rfl⟩ := (range_iff _ _).mp hb
  cases i with
  | zero => exact not_02
  | succ i =>
    intro m
    exact ne _ ((range_iff _ _).mpr ⟨i,rfl⟩) (smem.mp m).symm

theorem no_back (n : Nat) {b : S} (hb : b ∈ᵥ orbit (num (n+2)) sing) :
    ¬b ∈ᵥ num (n+2) := by
  obtain ⟨i,rfl⟩ := (range_iff _ _).mp hb
  clear hb
  induction i with
  | zero => exact ir _
  | succ i ih => exact fun v => ih (transitive _ (self_s _) v)

theorem clean_orbit (n : Nat) : ∃ a : S, ¬a ∈ᵥ num (n+2) ∧ ¬(num (n+2) : S) ∈ᵥ a ∧
    ∀ b, b ∈ᵥ a → sing b ∈ᵥ a ∧ ¬(num (n+2) : S) ∈ᵥ b := by
  let x : S := num (n+2)
  let a := orbit (sing (sing x)) sing
  have neq (b : S) (h : b ∈ᵥ a) : x ≠ b := by
    rcases in_orbit h with e|⟨d,e⟩ <;> rw [e] <;> exact not_single n _
  refine ⟨a,no_four (self_s x) (self_s _) (start_in _ _),fun h => neq x h rfl,?_⟩
  intro b hb
  refine ⟨next_in hb,?_⟩
  obtain ⟨i,rfl⟩ := (range_iff _ _).mp hb
  cases i with
  | zero => exact fun m => apart x (smem.mp m)
  | succ i =>
    intro m
    exact neq _ ((range_iff _ _).mpr ⟨i,rfl⟩) (smem.mp m)

variable [Images S] [Unions S]

noncomputable def select (a : S) (P : S → Prop) : S := by
  classical
  exact Unions.join (image (fun z => if P z then sing z else zero) a)

@[simp] theorem sel {c a : S} {P : S → Prop} :
    c ∈ᵥ select a P ↔ c ∈ᵥ a ∧ P c := by
  classical
  rw [select,mem_join]
  constructor
  · rintro ⟨u,hu,hc⟩
    obtain ⟨z,hz,rfl⟩ := in_image.mp hu
    split at hc
    · next p =>
      obtain rfl := smem.mp hc
      exact ⟨hz,p⟩
    · exact (empty _ hc).elim
  · rintro ⟨h,p⟩
    exact ⟨sing c,in_image.mpr ⟨c,h,by simp [p]⟩,self_s _⟩

noncomputable def erase (a t : S) := select a (· ≠ t)
@[simp] theorem erased {c a t : S} : c ∈ᵥ erase a t ↔ c ∈ᵥ a ∧ c ≠ t := sel

theorem escape {x : S} (hx : Gap x) (a : S) :
    ∃ b, ¬b ∈ᵥ a ∧ ¬x ∈ᵥ b ∧ Contained b a := by
  let b := erase a x
  by_cases e : b ∈ᵥ a
  · have eq : b = x := Classical.byContradiction fun z => ir b (erased.mpr ⟨e,z⟩)
    obtain ⟨d,s,ne,nd⟩ := hx
    have sx : Contained x a := by rw [←eq];exact fun _ h => (erased.mp h).1
    refine ⟨d,?_,fun xd => ir x (s x xd),fun t ht => sx _ (s _ ht)⟩
    intro da
    exact nd (eq ▸ (show d ∈ᵥ b from erased.mpr ⟨da,ne⟩))
  · exact ⟨b,e,by simp [b],fun _ h => (erased.mp h).1⟩

omit [Images S] [Unions S] in
theorem lim_num {a : S} (h : Limit a) (n : Nat) : num n ∈ᵥ a := by
  induction n with
  | zero => exact h.base
  | succ n ih => exact h.close _ _ ih ih

theorem lim_sub {a : S} (h : Limit a) (n : Nat) {b : S} (s : Contained b (num n)) :
    b ∈ᵥ a := by
  induction n generalizing b with
  | zero => rw [eq_empty fun t ht => empty _ (s t ht)];exact h.base
  | succ n ih =>
    by_cases v : num n ∈ᵥ b
    · let z := erase b (num n)
      have sz : Contained z (num n) := fun t ht =>
        (ins.mp (s t (erased.mp ht).1)).resolve_left (erased.mp ht).2
      have e : b = add (num n) z := by
        apply Frame.ext
        intro t
        rw [insert_iff,erased]
        exact ⟨fun ht => by by_cases p : t = num n; exact .inl p;exact .inr ⟨ht,p⟩,
          fun k => k.elim (fun q => q.symm ▸ v) And.left⟩
      rw [e]
      exact h.close _ _ (lim_num h n) (ih sz)
    · exact ih fun t ht => (ins.mp (s t ht)).resolve_left fun e => v (e ▸ ht)

end Rayo.Examples
