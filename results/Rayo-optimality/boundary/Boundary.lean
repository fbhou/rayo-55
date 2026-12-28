import Manual
namespace Rayo55.Boundary

universe u
open Rayo55 Frame
local infix:50 " ∈ᵥ " => Frame.mem

class Extra (S : Type u) [Frame S] where
  join : S → S
  power : S → S
  images : S → S
  remove : S → S → S
  join_iff (x a : S) : x ∈ᵥ join a ↔ ∃ t, t ∈ᵥ a ∧ x ∈ᵥ t
  pow_iff (x a : S) : x ∈ᵥ power a ↔ ∀ t, t ∈ᵥ x → t ∈ᵥ a
  images_iff (x a : S) : x ∈ᵥ images a ↔ ∃ t, t ∈ᵥ a ∧ x = sing t
  remove_iff (x a b : S) : x ∈ᵥ remove a b ↔ x ∈ᵥ a ∧ ¬ x ∈ᵥ b

open Extra
variable {S : Type u} [Frame S]
def Larger (P : S → Prop) := ∀ n, ¬UniqueAt P (num (n+3))
theorem pos {P : S → Prop} (h : ∀ n, P (num (n+3))) : Larger P := by
  intro n hp
  have ht : (num (n+3) : S) ∈ᵥ num (n+1+3) := step _
  rw [hp.2 _ (h (n+1))] at ht
  exact ir _ ht

theorem neg {P : S → Prop} (h : ∀ n, ¬P (num (n+3))) : Larger P :=
  fun n hp => h n hp.1

theorem bigger {P : S → Prop} (h : ∀ n, P (num (n+3)) → P (num (n+4))) : Larger P := by
  intro n hp
  have ht : (num (n+3) : S) ∈ᵥ num (n+4) := step _
  rw [hp.2 _ (h n hp.1)] at ht
  exact ir _ ht

theorem two (n : Nat) : (num 2 : S) ∈ᵥ num (n+3) := by
  induction n with
  | zero => exact step _
  | succ n ih => exact ins.mpr (.inr ih)

theorem low {P : S → Prop} (h : P (num 2)) : Larger P := by
  intro n hp
  have ht := two (S := S) n
  rw [hp.2 _ h] at ht
  exact ir _ ht

theorem lastPair (n : Nat) {v : S} (h : v ∈ᵥ (num (n+3) : S)) {z : S}
    (hz : z ∈ᵥ v) (bad : (num (n+1) : S) ∈ᵥ z) : False := by
  have hv : z ∈ᵥ (num (n+2) : S) := by
    rcases ins.mp h with rfl|h'
    · exact hz
    · exact transitive (n+2) hz h'
  rcases ins.mp hv with rfl|h'
  · exact ir _ bad
  · exact cycle bad h'

theorem descend {x a : S} (h0 : zero ∈ᵥ x) (h1 : sing zero ∈ᵥ x) (na : ¬a ∈ᵥ x) :
    ∃ c d, c ∈ᵥ a ∧ d ∈ᵥ c := by
  classical
  apply Classical.byContradiction
  intro no
  have noelem : ∀ c, c ∈ᵥ a → c = zero := by
    intro c hc
    exact Frame.ext _ _ fun d =>
      ⟨fun hd => (no ⟨c,d,hc,hd⟩).elim,fun hd => (empty _ hd).elim⟩
  by_cases pos : ∃ c, c ∈ᵥ a
  · obtain ⟨c,hc⟩ := pos
    have e : a = sing zero := by
      apply Frame.ext
      intro t
      rw [smem]
      exact ⟨noelem t,fun h => (h.trans (noelem c hc).symm).symm ▸ hc⟩
    exact na (e.symm ▸ h1)
  · have e : a = zero := Frame.ext _ _ fun c =>
      ⟨fun hc => (pos ⟨c,hc⟩).elim,fun hc => (empty _ hc).elim⟩
    exact na (e.symm ▸ h0)

theorem noLoop {t : S} (h : Relation.TransGen mem t t) : False := by
  obtain ⟨y,rfl,m⟩ := minimal (fun y => y=t) t rfl
  exact m y h rfl

theorem loop3 {a b c : S} (ab : a ∈ᵥ b) (bc : b ∈ᵥ c) (ca : c ∈ᵥ a) : False :=
  noLoop (.tail (.tail (.single ab) bc) ca)

theorem loop4 {a b c d : S} (ab : a ∈ᵥ b) (bc : b ∈ᵥ c) (cd : c ∈ᵥ d) (da : d ∈ᵥ a) :
    False := noLoop (.tail (.tail (.tail (.single ab) bc) cd) da)

theorem loop5 {a b c d e : S} (ab : a ∈ᵥ b) (bc : b ∈ᵥ c) (cd : c ∈ᵥ d) (de : d ∈ᵥ e) (ea : e ∈ᵥ a) :
    False := noLoop (.tail (.tail (.tail (.tail (.single ab) bc) cd) de) ea)

theorem nestedTrans (n : Nat) {a b c : S} (ab : a ∈ᵥ b) (bc : b ∈ᵥ c)
    (cx : c ∈ᵥ (num n : S)) : a ∈ᵥ c := by
  induction n generalizing c with
  | zero => exact (empty _ cx).elim
  | succ k ih =>
    rcases ins.mp cx with rfl | h
    · exact transitive _ ab bc
    · exact ih bc h

theorem lastNoLift (n : Nat) {a : S} (h : a ∈ᵥ num (n+3)) : ¬ (num (n+2) : S) ∈ᵥ a := by
  intro e
  rcases ins.mp h with rfl | hh
  · exact ir _ e
  · exact cycle e hh

theorem strongEmpty (n : Nat) {q : S} (e : q ∈ᵥ num (n+3)) (h : q ≠ zero) : zero ∈ᵥ q := by
  have ind : ∀ k, (q : S) ∈ᵥ num k → zero ∈ᵥ q := by
    intro k
    induction k with
    | zero => exact fun bad => (empty _ bad).elim
    | succ k ih =>
      intro hq
      rcases ins.mp hq with rfl|h'
      · cases k with
        | zero => exact (h rfl).elim
        | succ l => exact mem0 _
      · exact ih h'
  exact ind _ e

theorem chain {a b : S} (h : b ∈ᵥ orbit a succ) (t : S) (ht : t ∈ᵥ a) : t ∈ᵥ b := by
  obtain ⟨i,rfl⟩ := (range_iff _ _).mp h
  clear h
  induction i with
  | zero => exact ht
  | succ i ih => exact ins.mpr (.inr ih)

theorem minMember {a t : S} (h : t ∈ᵥ a) :
    ∃ b, b ∈ᵥ a ∧ ∀ d, d ∈ᵥ a → ¬d ∈ᵥ b := by
  obtain ⟨b,hb,hh⟩ := minimal (fun u => u ∈ᵥ a) t h
  exact ⟨b,hb,fun d hd ed => hh d (.single ed) hd⟩

theorem reaches_seed {a b : S} (h : b ∈ᵥ orbit a succ) : a ∈ᵥ succ b := by
  obtain ⟨i,rfl⟩ := (range_iff _ _).mp h
  clear h
  induction i with
  | zero => exact step _
  | succ i ih => exact ins.mpr (.inr ih)

theorem twoIncomparable (n : Nat) :
    ∃ a b : S, a ≠ b ∧ num (n+3) ∈ᵥ a ∧ num (n+3) ∈ᵥ b ∧ ¬a ∈ᵥ b ∧ ¬b ∈ᵥ a := by
  let x : S := num (n+3)
  let u := sing x
  let v := pair x zero
  have h : u ≠ v := by
    intro eq
    have p : zero ∈ᵥ u := eq.symm ▸ snd_p x zero
    exact nz (n+1) (smem.mp p).symm
  refine ⟨u,v,h,self_s _,fst_p _ _,?_,?_⟩
  · intro uv
    rcases pmem.mp uv with ux|uz
    · exact apart x ux.symm
    · exact empty x (uz ▸ self_s x)
  · intro vu
    have eq : v = x := smem.mp vu
    have xv : x ∈ᵥ v := fst_p _ _
    exact ir x (eq ▸ xv)

theorem choices {x b : S} (z : x ≠ zero) :
    ∃ d : S, (d = sing x ∨ d = pair x zero) ∧ b ≠ d ∧ x ∈ᵥ d ∧
      ∀ c, c ∈ᵥ d → ¬x ∈ᵥ c := by
  have ne : sing x ≠ pair x zero := by
    intro e
    have hz : zero ∈ᵥ sing x := e.symm ▸ snd_p x zero
    exact z (smem.mp hz).symm
  obtain ⟨d,hd,hb⟩ := avoid_one ne b
  refine ⟨d,hd,hb,?_,?_⟩
  · rcases hd with rfl|rfl
    · exact self_s _
    · exact fst_p _ _
  · intro c hc xc
    have hx := ir x
    have h0 := empty x
    grind [smem,pmem]

theorem no13 (n : Nat) : ¬ (num (n+3) : S) ∈ᵥ zero := empty _

theorem closed_base [Extra S] (x : S) :
    ∃ a, x ∈ᵥ a ∧ zero ∈ᵥ a ∧ ∀ b : S, b ∈ᵥ a → sing b ∈ᵥ a := by
  let u := orbit x sing
  let v := orbit (zero : S) sing
  refine ⟨join (pair u v),?_,?_,?_⟩
  · exact (join_iff _ _).mpr ⟨u,fst_p _ _,start_in _ _⟩
  · exact (join_iff _ _).mpr ⟨v,snd_p _ _,start_in _ _⟩
  · intro b hb
    obtain ⟨t,ht,bt⟩ := (join_iff _ _).mp hb
    rcases pmem.mp ht with rfl|rfl
    · exact (join_iff _ _).mpr ⟨u,fst_p _ _,next_in bt⟩
    · exact (join_iff _ _).mpr ⟨v,snd_p _ _,next_in bt⟩

theorem outside {a b c : S} (ha : zero ∈ᵥ a)
    (h : ∀ t, t ∈ᵥ a → sing t ∈ᵥ a) (cb : c ∈ᵥ a) (ba : ¬b ∈ᵥ a) :
    ∃ d, d ∈ᵥ b ∧ c ≠ d := by
  apply Classical.byContradiction
  intro bad
  by_cases e : ∃ t, t ∈ᵥ b
  · obtain ⟨u,hu⟩ := e
    have only : ∀ t, t ∈ᵥ b → c = t := fun t ht => Classical.byContradiction (fun ne => bad ⟨t,ht,ne⟩)
    have same : b = sing c := by
      apply Frame.ext
      intro t
      rw [smem]
      exact ⟨fun ht => (only t ht).symm,fun eq => (eq.trans (only u hu)).symm ▸ hu⟩
    exact ba (same.symm ▸ h c cb)
  · have same : b = zero := Frame.ext _ _ (fun t => ⟨fun ht => (e ⟨_,ht⟩).elim,fun ht => (empty t ht).elim⟩)
    exact ba (same.symm ▸ ha)

theorem numMember {a : S} {n : Nat} (h : a ∈ᵥ num n) : ∃ k, a = num k := by
  induction n with
  | zero => exact (empty _ h).elim
  | succ n ih =>
    rcases ins.mp h with e|ht
    · exact ⟨n,e⟩
    · exact ih ht

theorem hasMax (n : Nat) (P : S → Prop) (t : S) (ht : P t) (h : t ∈ᵥ num n) :
    ∃ b, P b ∧ b ∈ᵥ num n ∧ ∀ c, P c → c ∈ᵥ (num n : S) → ¬ b ∈ᵥ c := by
  induction n with
  | zero => exact (empty _ h).elim
  | succ n ih =>
    by_cases p : P (num n)
    · refine ⟨num n,p,step _,?_⟩
      intro c _ hc
      rcases ins.mp hc with rfl|e
      · exact ir _
      · exact fun bad => cycle e bad
    · have low : t ∈ᵥ num n := by
        rcases ins.mp h with eq|e
        · exact (p (eq ▸ ht)).elim
        · exact e
      obtain ⟨b,pb,bb,f⟩ := ih low
      refine ⟨b,pb,ins.mpr (.inr bb),?_⟩
      intro c pc hc
      rcases ins.mp hc with eq|e
      · exact (p (eq ▸ pc)).elim
      · exact f c pc e

theorem avoidX {b x : S} (ne : b ≠ zero) (ns : b ≠ sing x) :
    ∃ c, c ∈ᵥ b ∧ x ≠ c := by
  apply Classical.byContradiction
  intro h
  have only : ∀ c, c ∈ᵥ b → x = c := fun c hc => Classical.byContradiction (fun nx => h ⟨c,hc,nx⟩)
  by_cases p : ∃ u, u ∈ᵥ b
  · obtain ⟨u,hu⟩ := p
    apply ns
    apply Frame.ext
    intro c
    rw [smem]
    exact ⟨fun hc => (only c hc).symm, fun e => (e.trans (only _ hu)).symm ▸ hu⟩
  · exact ne (Frame.ext _ _ fun c => ⟨fun hc => (p ⟨c,hc⟩).elim,fun e => (empty c e).elim⟩)

-- Normalized cases.


theorem T0 : Larger (fun x : S => ∀ a, ∀ b, ∀ c, ∃ d, (x ∈ᵥ d ∧ (¬(a ∈ᵥ b) ∨ ¬(b ∈ᵥ c) ∨ ¬(x ∈ᵥ a) ∨ d ∈ᵥ c))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨d,hd⟩ := h (sing x) (sing (sing x)) (sing (sing (sing x)))
  have bad := apart x
  simp only [smem] at hd
  grind [smem]

theorem T1 : Larger (fun x : S => ∀ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ (¬(a ∈ᵥ b) ∨ ¬(c = d))) ∨ ¬(x ∈ᵥ b) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing x) ∈ᵥ x := fun e => cycle (self_s x) e
  obtain ⟨d,hd⟩ := h (sing x) (pair (sing x) x) x
  grind [smem,pmem]

theorem T2 : Larger (fun x : S => ∀ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ (¬(a ∈ᵥ b) ∨ ¬(c = d) ∨ ¬(x ∈ᵥ b))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing x) ∈ᵥ x := fun e => cycle (self_s x) e
  obtain ⟨d,hd⟩ := h (sing x) (pair (sing x) x) x
  grind [smem,pmem]

theorem T3 : Larger (fun x : S => ∀ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ (¬(a ∈ᵥ b) ∨ ¬(c ∈ᵥ b) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing x)) ∈ᵥ x := fun e => loop3 (self_s x) (self_s (sing x)) e
  obtain ⟨d,hd⟩ := h (sing (sing x)) (sing (sing (sing x))) (sing (sing x))
  grind [smem,pmem]

theorem T4 : Larger (fun x : S => ∀ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ (¬(b = d) ∨ ¬(x ∈ᵥ c))) ∨ ¬(a ∈ᵥ c) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing x) ∈ᵥ x := fun e => cycle (self_s x) e
  obtain ⟨d,hd⟩ := h (sing x) x (pair (sing x) x)
  grind [smem,pmem]

theorem T5 : Larger (fun x : S => ∀ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ (¬(b ∈ᵥ c) ∨ ¬(c ∈ᵥ d))) ∨ ¬(x ∈ᵥ b) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing (sing x)))) ∈ᵥ x := fun e => loop5 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) (self_s (sing (sing (sing x)))) e
  obtain ⟨d,hd⟩ := h (sing (sing (sing (sing x)))) (sing x) (sing (sing x))
  grind [smem,pmem]

theorem T6 : Larger (fun x : S => ∀ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ (¬(b ∈ᵥ c) ∨ ¬(c ∈ᵥ d) ∨ ¬(x ∈ᵥ b))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing (sing x)))) ∈ᵥ x := fun e => loop5 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) (self_s (sing (sing (sing x)))) e
  obtain ⟨d,hd⟩ := h (sing (sing (sing (sing x)))) (sing x) (sing (sing x))
  grind [smem,pmem]

theorem T7 : Larger (fun x : S => ∀ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ (¬(b ∈ᵥ d) ∨ ¬(x ∈ᵥ c))) ∨ ¬(c ∈ᵥ b) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing (sing x)))) ∈ᵥ x := fun e => loop5 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) (self_s (sing (sing (sing x)))) e
  obtain ⟨d,hd⟩ := h (sing (sing (sing (sing x)))) (sing (sing x)) (sing x)
  grind [smem,pmem]

theorem T8 : Larger (fun x : S => ∀ a, ∀ b, ∀ c, ∃ d, ((x ∈ᵥ d ∧ (¬(a ∈ᵥ b) ∨ ¬(b ∈ᵥ c) ∨ d ∈ᵥ c)) ∨ ¬(x ∈ᵥ a))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨d,hd⟩ := h (sing x) (sing (sing x)) (sing (sing (sing x)))
  have bad := apart x
  simp only [smem] at hd
  grind [smem]

theorem T9 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∀ d, (x ∈ᵥ c ∧ (¬(a ∈ᵥ d) ∨ ¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ a) ∨ c ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let a := sing x
  let d := sing a
  obtain ⟨c,hc⟩ := h a (sing d)
  have h' := hc d
  have bad := apart x
  grind [smem]

theorem T10 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ a ∧ (¬(a ∈ᵥ d) ∨ ¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ c))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let a := sing (sing x)
  let d := sing a
  obtain ⟨c,hc⟩ := h a (sing d)
  have h' := hc d
  have bad : ¬a ∈ᵥ x := fun e => loop3 (self_s x) (self_s _) e
  grind [smem]

theorem T11 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ a ∧ (¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ a))) ∨ ¬(b ∈ᵥ a) ∨ x ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let a := orbit (zero : S) sing
  obtain ⟨c,hc⟩ := h a zero
  have base : zero ∈ᵥ a := start_in _ _
  have na : ¬x ∈ᵥ a := fun e => (avoid_orbit (n+1) e).1 rfl
  have h0 := hc zero
  have ca : c ∈ᵥ a := by grind
  have sc : sing c ∈ᵥ a := next_in ca
  have h1 := hc (sing c)
  have h2 := self_s c
  have h3 : ¬x ∈ᵥ c := (avoid_orbit (n+1) ca).2
  have h4 : ¬x ∈ᵥ sing c := (avoid_orbit (n+1) sc).2
  grind

theorem T12 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ a ∧ (¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ a) ∨ x = c)) ∨ ¬(b ∈ᵥ a))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let a := orbit (zero : S) sing
  obtain ⟨c,hc⟩ := h a zero
  have base : zero ∈ᵥ a := start_in _ _
  have na : ¬x ∈ᵥ a := fun e => (avoid_orbit (n+1) e).1 rfl
  have h0 := hc zero
  have ca : c ∈ᵥ a := by grind
  have sc : sing c ∈ᵥ a := next_in ca
  have h1 := hc (sing c)
  have h2 := self_s c
  have h3 : ¬x ∈ᵥ c := (avoid_orbit (n+1) ca).2
  have h4 : ¬x ∈ᵥ sing c := (avoid_orbit (n+1) sc).2
  grind

theorem T13 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ a ∧ (¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ a) ∨ x ∈ᵥ a)) ∨ ¬(b ∈ᵥ a))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let a := orbit (zero : S) sing
  obtain ⟨c,hc⟩ := h a zero
  have base : zero ∈ᵥ a := start_in _ _
  have na : ¬x ∈ᵥ a := fun e => (avoid_orbit (n+1) e).1 rfl
  have h0 := hc zero
  have ca : c ∈ᵥ a := by grind
  have sc : sing c ∈ᵥ a := next_in ca
  have h1 := hc (sing c)
  have h2 := self_s c
  have h3 : ¬x ∈ᵥ c := (avoid_orbit (n+1) ca).2
  have h4 : ¬x ∈ᵥ sing c := (avoid_orbit (n+1) sc).2
  grind

theorem T14 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ a ∧ (¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ a) ∨ x ∈ᵥ c)) ∨ ¬(b ∈ᵥ a))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let a := orbit (zero : S) sing
  obtain ⟨c,hc⟩ := h a zero
  have base : zero ∈ᵥ a := start_in _ _
  have na : ¬x ∈ᵥ a := fun e => (avoid_orbit (n+1) e).1 rfl
  have h0 := hc zero
  have ca : c ∈ᵥ a := by grind
  have sc : sing c ∈ᵥ a := next_in ca
  have h1 := hc (sing c)
  have h2 := self_s c
  have h3 : ¬x ∈ᵥ c := (avoid_orbit (n+1) ca).2
  have h4 : ¬x ∈ᵥ sing c := (avoid_orbit (n+1) sc).2
  grind

theorem T15 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ a ∧ (¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ a) ∨ x ∈ᵥ d)) ∨ ¬(b ∈ᵥ a))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let a := orbit (zero : S) sing
  obtain ⟨c,hc⟩ := h a zero
  have base : zero ∈ᵥ a := start_in _ _
  have na : ¬x ∈ᵥ a := fun e => (avoid_orbit (n+1) e).1 rfl
  have h0 := hc zero
  have ca : c ∈ᵥ a := by grind
  have sc : sing c ∈ᵥ a := next_in ca
  have h1 := hc (sing c)
  have h2 := self_s c
  have h3 : ¬x ∈ᵥ c := (avoid_orbit (n+1) ca).2
  have h4 : ¬x ∈ᵥ sing c := (avoid_orbit (n+1) sc).2
  grind

theorem T16 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, (¬(a = c) ∧ c ∈ᵥ x ∧ d ∈ᵥ c ∧ (¬(b = c) ∨ ¬(d ∈ᵥ x)))) := by
  apply bigger
  intro n h
  intro a b
  obtain ⟨c,d,hd⟩ := h a b
  have hx := transitive (n+3) hd.2.2.1 hd.2.1
  have cx : c ∈ᵥ num (n+4) := ins.mpr (.inr hd.2.1)
  exact ⟨c,d,by grind⟩

theorem T17 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, (¬(a = c) ∧ c ∈ᵥ x ∧ d ∈ᵥ c ∧ (¬(b = d) ∨ ¬(b ∈ᵥ x)))) := by
  apply bigger
  intro n h
  intro a b
  obtain ⟨c,d,hd⟩ := h a b
  have hx := transitive (n+3) hd.2.2.1 hd.2.1
  have cx : c ∈ᵥ num (n+4) := ins.mpr (.inr hd.2.1)
  exact ⟨c,d,by grind⟩

theorem T18 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, (¬(a = c) ∧ c ∈ᵥ x ∧ d ∈ᵥ c ∧ (¬(b = d) ∨ ¬(d ∈ᵥ x)))) := by
  apply bigger
  intro n h
  intro a b
  obtain ⟨c,d,hd⟩ := h a b
  have hx := transitive (n+3) hd.2.2.1 hd.2.1
  have cx : c ∈ᵥ num (n+4) := ins.mpr (.inr hd.2.1)
  exact ⟨c,d,by grind⟩

theorem T19 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ d ∧ d ∈ᵥ x ∧ (¬(a ∈ᵥ b) ∨ ¬(b ∈ᵥ x) ∨ a ∈ᵥ c))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let u : S := num (n+1)
  let v : S := num (n+2)
  obtain ⟨c,d,hcd⟩ := h u v
  have uv : u ∈ᵥ v := step _
  have vx : v ∈ᵥ x := step _
  have cd : c ∈ᵥ d := by grind
  have dx : d ∈ᵥ x := by grind
  exact lastPair n dx cd (by grind)

theorem T20 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((¬(a = c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ ¬(x ∈ᵥ a) ∨ b ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing x) (sing (sing (sing x)))
  grind [smem,pmem]

theorem T21 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((¬(a ∈ᵥ c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ ¬(x ∈ᵥ a) ∨ b ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing (sing x)))) ∈ᵥ x := fun e => loop5 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) (self_s (sing (sing (sing x)))) e
  obtain ⟨c,d,hd⟩ := h (sing x) (sing (sing (sing (sing x))))
  grind [smem,pmem]

theorem T22 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b = c) ∨ ¬(x = a))) ∨ a ∈ᵥ x)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  intro a b
  have hx0 : zero ∈ᵥ x := mem0 (n+2)
  have hx1 : sing zero ∈ᵥ x := mem1 (n+1)
  have hx2 : (num 2 : S) ∈ᵥ x := two n
  have ss := self_s (zero : S)
  have s1 : sing zero ∈ᵥ (num 2 : S) := mem1 0
  have ne : (zero : S) ≠ sing zero := apart zero
  have ne2 : sing zero ≠ (num 2 : S) := (not_single 0 zero).symm
  by_cases ha : a ∈ᵥ x
  · exact ⟨zero,zero,Or.inr ha⟩
  obtain ⟨c,d,ca,dc⟩ := descend hx0 hx1 ha
  by_cases he : x = a
  · by_cases be : b = sing zero
    · first | exact ⟨num 2,sing zero,by grind⟩ | exact ⟨sing zero,zero,by grind [empty]⟩
    · first | exact ⟨sing zero,zero,by grind [empty]⟩ | exact ⟨num 2,sing zero,by grind⟩
  exact ⟨c,d,by grind⟩

theorem T23 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b = c) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing x))) (sing (sing x))
  grind [smem,pmem]

theorem T24 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b = d) ∨ ¬(x = a))) ∨ a ∈ᵥ x)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  intro a b
  have hx0 : zero ∈ᵥ x := mem0 (n+2)
  have hx1 : sing zero ∈ᵥ x := mem1 (n+1)
  have hx2 : (num 2 : S) ∈ᵥ x := two n
  have ss := self_s (zero : S)
  have s1 : sing zero ∈ᵥ (num 2 : S) := mem1 0
  have ne : (zero : S) ≠ sing zero := apart zero
  have ne2 : sing zero ≠ (num 2 : S) := (not_single 0 zero).symm
  by_cases ha : a ∈ᵥ x
  · exact ⟨zero,zero,Or.inr ha⟩
  obtain ⟨c,d,ca,dc⟩ := descend hx0 hx1 ha
  by_cases he : x = a
  · by_cases be : b = zero
    · first | exact ⟨num 2,sing zero,by grind⟩ | exact ⟨sing zero,zero,by grind [empty]⟩
    · first | exact ⟨sing zero,zero,by grind [empty]⟩ | exact ⟨num 2,sing zero,by grind⟩
  exact ⟨c,d,by grind⟩

theorem T25 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b = d) ∨ ¬(x = c))) ∨ a ∈ᵥ x)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  intro a b
  have hx0 : zero ∈ᵥ x := mem0 (n+2)
  have hx1 : sing zero ∈ᵥ x := mem1 (n+1)
  have hx2 : (num 2 : S) ∈ᵥ x := two n
  have ss := self_s (zero : S)
  have s1 : sing zero ∈ᵥ (num 2 : S) := mem1 0
  have ne : (zero : S) ≠ sing zero := apart zero
  have ne2 : sing zero ≠ (num 2 : S) := (not_single 0 zero).symm
  by_cases ha : a ∈ᵥ x
  · exact ⟨zero,zero,Or.inr ha⟩
  obtain ⟨c,d,ca,dc⟩ := descend hx0 hx1 ha
  by_cases he : x = c
  · by_cases be : b = zero
    · exact ⟨x,sing zero,by grind⟩
    · exact ⟨x,zero,by grind⟩
  exact ⟨c,d,by grind⟩

theorem T26 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b = d) ∨ ¬(x ∈ᵥ a))) ∨ a ∈ᵥ x)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  intro a b
  have hx0 : zero ∈ᵥ x := mem0 (n+2)
  have hx1 : sing zero ∈ᵥ x := mem1 (n+1)
  have hx2 : (num 2 : S) ∈ᵥ x := two n
  have ss := self_s (zero : S)
  have s1 : sing zero ∈ᵥ (num 2 : S) := mem1 0
  have ne : (zero : S) ≠ sing zero := apart zero
  have ne2 : sing zero ≠ (num 2 : S) := (not_single 0 zero).symm
  by_cases ha : a ∈ᵥ x
  · exact ⟨zero,zero,Or.inr ha⟩
  obtain ⟨c,d,ca,dc⟩ := descend hx0 hx1 ha
  by_cases he : x ∈ᵥ a
  · by_cases be : b = zero
    · exact ⟨x,sing zero,by grind⟩
    · exact ⟨x,zero,by grind⟩
  exact ⟨c,d,by grind⟩

theorem T27 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b = d) ∨ ¬(x ∈ᵥ b))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing x))) (sing x)
  grind [smem,pmem]

theorem T28 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b = d) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing x))) (sing x)
  grind [smem,pmem]

theorem T29 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b ∈ᵥ a) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing x))) (sing (sing x))
  grind [smem,pmem]

theorem T30 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing x))) (sing x)
  grind [smem,pmem]

theorem T31 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b ∈ᵥ d) ∨ ¬(c ∈ᵥ x))) ∨ a ∈ᵥ x)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  intro a b
  have hx0 : zero ∈ᵥ x := mem0 (n+2)
  have hx1 : sing zero ∈ᵥ x := mem1 (n+1)
  have hx2 : (num 2 : S) ∈ᵥ x := two n
  have ss := self_s (zero : S)
  have s1 : sing zero ∈ᵥ (num 2 : S) := mem1 0
  have ne : (zero : S) ≠ sing zero := apart zero
  have ne2 : sing zero ≠ (num 2 : S) := (not_single 0 zero).symm
  by_cases ha : a ∈ᵥ x
  · exact ⟨zero,zero,Or.inr ha⟩
  obtain ⟨c,d,ca,dc⟩ := descend hx0 hx1 ha
  by_cases he : c ∈ᵥ x
  · have nc : c ≠ zero := fun eq => empty _ (eq ▸ dc)
    have zz := strongEmpty n he nc
    exact ⟨c,zero,by grind [empty]⟩
  exact ⟨c,d,by grind⟩

theorem T32 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b ∈ᵥ d) ∨ ¬(d ∈ᵥ x))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let u := sing (zero : S)
  let a := sing (sing u)
  obtain ⟨c,d,hc⟩ := h a zero
  have bad : ¬a ∈ᵥ x := by
    intro e
    have q := transitive (n+3) (self_s (sing u)) e
    have w := nestedTrans (n+3) (self_s zero) (self_s u) q
    exact apart zero (smem.mp w)
  have t : u ∈ᵥ x := mem1 (n+1)
  grind [smem]

theorem T33 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b ∈ᵥ d) ∨ ¬(x = a))) ∨ a ∈ᵥ x)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  intro a b
  have hx0 : zero ∈ᵥ x := mem0 (n+2)
  have hx1 : sing zero ∈ᵥ x := mem1 (n+1)
  have hx2 : (num 2 : S) ∈ᵥ x := two n
  have ss := self_s (zero : S)
  have s1 : sing zero ∈ᵥ (num 2 : S) := mem1 0
  have ne : (zero : S) ≠ sing zero := apart zero
  have ne2 : sing zero ≠ (num 2 : S) := (not_single 0 zero).symm
  by_cases ha : a ∈ᵥ x
  · exact ⟨zero,zero,Or.inr ha⟩
  obtain ⟨c,d,ca,dc⟩ := descend hx0 hx1 ha
  by_cases he : x = a
  · by_cases be : b = sing zero
    · first | exact ⟨num 2,sing zero,by grind⟩ | exact ⟨sing zero,zero,by grind [empty]⟩
    · first | exact ⟨sing zero,zero,by grind [empty]⟩ | exact ⟨num 2,sing zero,by grind⟩
  exact ⟨c,d,by grind⟩

theorem T34 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b ∈ᵥ d) ∨ ¬(x = b))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing x))) x
  grind [smem,pmem]

theorem T35 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b ∈ᵥ d) ∨ ¬(x ∈ᵥ a))) ∨ a ∈ᵥ x)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  intro a b
  have hx0 : zero ∈ᵥ x := mem0 (n+2)
  have hx1 : sing zero ∈ᵥ x := mem1 (n+1)
  have hx2 : (num 2 : S) ∈ᵥ x := two n
  have ss := self_s (zero : S)
  have s1 : sing zero ∈ᵥ (num 2 : S) := mem1 0
  have ne : (zero : S) ≠ sing zero := apart zero
  have ne2 : sing zero ≠ (num 2 : S) := (not_single 0 zero).symm
  by_cases ha : a ∈ᵥ x
  · exact ⟨zero,zero,Or.inr ha⟩
  obtain ⟨c,d,ca,dc⟩ := descend hx0 hx1 ha
  by_cases he : x ∈ᵥ a
  · exact ⟨x,zero,by grind [empty]⟩
  exact ⟨c,d,by grind⟩

theorem T36 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b ∈ᵥ d) ∨ ¬(x ∈ᵥ b))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing (sing x)))) ∈ᵥ x := fun e => loop5 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) (self_s (sing (sing (sing x)))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing (sing x)))) (sing x)
  grind [smem,pmem]

theorem T37 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b ∈ᵥ d) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing x))) x
  grind [smem,pmem]

theorem T38 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(b ∈ᵥ x) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing x))) zero
  have hz : (zero : S) ∈ᵥ x := mem0 (n+2)
  grind [smem,pmem]

theorem T39 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(c ∈ᵥ b) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing x))) (sing (sing (sing x)))
  grind [smem,pmem]

theorem T40 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ a ∧ d ∈ᵥ c ∧ (¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨c,d,hd⟩ := h (sing (sing (sing x))) (sing (sing x))
  grind [smem,pmem]

theorem T41 : Larger (fun x : S => ∀ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ d ∧ d ∈ᵥ x ∧ (¬(a ∈ᵥ x) ∨ b ∈ᵥ c)) ∨ ¬(b ∈ᵥ a))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let u : S := num (n+1)
  let v : S := num (n+2)
  obtain ⟨c,d,hcd⟩ := h v u
  have uv : u ∈ᵥ v := step _
  have vx : v ∈ᵥ x := step _
  have cd : c ∈ᵥ d := by grind
  have dx : d ∈ᵥ x := by grind
  exact lastPair n dx cd (by grind)

theorem T42 : Larger (fun x : S => ∀ a, ∃ b, ∀ c, ∀ d, (¬(c ∈ᵥ a) ∨ ¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ a) ∨ ¬(x ∈ᵥ c) ∨ b ∈ᵥ d)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨u,v,ne,h1,h2⟩ := two_links (S := S) (n+1)
  let a := add x (add u (add v (pair (sing u) (sing v))))
  obtain ⟨b,hb⟩ := h a
  have hu := hb u (sing u)
  have hv := hb v (sing v)
  have ma : u ∈ᵥ a := by simp [a,insert_iff]
  have mb : v ∈ᵥ a := by simp [a,insert_iff]
  have mc : sing u ∈ᵥ a := by simp [a,insert_iff,pmem]
  have md : sing v ∈ᵥ a := by simp [a,insert_iff,pmem]
  have mx : x ∈ᵥ a := by simp [a,insert_iff]
  grind [smem]

theorem T43 : Larger (fun x : S => ∀ a, ∃ b, ∀ c, ∀ d, (¬(c ∈ᵥ a) ∨ ¬(d ∈ᵥ c) ∨ ¬(x ∈ᵥ a) ∨ ¬(x ∈ᵥ d) ∨ b ∈ᵥ c)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨u,v,ne,h1,h2⟩ := two_links (S := S) (n+1)
  let a := add x (add u (add v (pair (sing u) (sing v))))
  obtain ⟨b,hb⟩ := h a
  have hu := hb (sing u) u
  have hv := hb (sing v) v
  have ma : u ∈ᵥ a := by simp [a,insert_iff]
  have mb : v ∈ᵥ a := by simp [a,insert_iff]
  have mc : sing u ∈ᵥ a := by simp [a,insert_iff,pmem]
  have md : sing v ∈ᵥ a := by simp [a,insert_iff,pmem]
  have mx : x ∈ᵥ a := by simp [a,insert_iff]
  grind [smem]

theorem T44 : Larger (fun x : S => ∀ a, ∃ b, ∀ c, ∃ d, (x ∈ᵥ b ∧ ((d ∈ᵥ b ∧ d ∈ᵥ c) ∨ ¬(c ∈ᵥ a) ∨ ¬(c ∈ᵥ b)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let a := succ x
  obtain ⟨b,hb⟩ := h a
  have xb : x ∈ᵥ b := (hb x).choose_spec.1
  obtain ⟨c,⟨ca,cb⟩,le⟩ := minimal (fun t => t ∈ᵥ a ∧ t ∈ᵥ b) x ⟨step x,xb⟩
  obtain ⟨d,_,dd⟩ := hb c
  have db : d ∈ᵥ b ∧ d ∈ᵥ c := by grind
  exact le d (.single db.2) ⟨transitive (n+4) db.2 ca,db.1⟩

theorem T45 : Larger (fun x : S => ∀ a, ∃ b, ∃ c, ∀ d, (b ∈ᵥ c ∧ c ∈ᵥ x ∧ (¬(a ∈ᵥ d) ∨ ¬(d ∈ᵥ x) ∨ a ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let a : S := num (n+1)
  let d : S := num (n+2)
  obtain ⟨b,c,hbc⟩ := h a
  have ad : a ∈ᵥ d := step _
  have dx : d ∈ᵥ x := step _
  obtain ⟨bc,cx,t⟩ := hbc d
  exact lastPair n cx bc (by grind)

theorem T46 : Larger (fun x : S => ∀ a, ∃ b, ∃ c, ∀ d, ((b ∈ᵥ a ∧ c ∈ᵥ b ∧ (¬(c ∈ᵥ x) ∨ ¬(d ∈ᵥ c))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let u := sing (zero : S)
  let a := sing (sing u)
  obtain ⟨b,c,bc⟩ := h a
  have h0 := bc zero
  have hh : ¬a ∈ᵥ x := by
    intro e
    have q := transitive (n+3) (self_s (sing u)) e
    have w := nestedTrans (n+3) (self_s zero) (self_s u) q
    exact apart zero (smem.mp w)
  have ux : u ∈ᵥ x := mem1 (n+1)
  have zu : zero ∈ᵥ u := self_s _
  grind [smem]

theorem T47 : Larger (fun x : S => ∀ a, ∃ b, ∃ c, ∀ d, ((b ∈ᵥ a ∧ c ∈ᵥ b ∧ (¬(d ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  let u := sing x
  let a := sing (sing (sing u))
  obtain ⟨b,c,bc⟩ := h a
  have bad : ¬a ∈ᵥ x := fun e => loop5 (self_s x) (self_s u) (self_s _) (self_s _) e
  have h0 := bc u
  grind [smem]

theorem T48 : Larger (fun x : S => ∀ a, ∃ b, ∃ c, ∃ d, ((¬(x = b) ∧ b ∈ᵥ c ∧ c ∈ᵥ a) ∨ (a ∈ᵥ d ∧ d ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing x)) ∈ᵥ x := fun e => loop3 (self_s x) (self_s (sing x)) e
  obtain ⟨b,c,d,hd⟩ := h (sing (sing x))
  have lift : ∀ d, (sing (sing x)) ∈ᵥ d → d ∈ᵥ x → False :=
    fun d hd dx => bad (transitive (n+3) hd dx)
  grind [smem,pmem]

theorem T49 : Larger (fun x : S => ∀ a, ∃ b, ∃ c, ∃ d, ((¬(x = b) ∧ b ∈ᵥ c ∧ c ∈ᵥ a) ∨ (a ∈ᵥ x ∧ d ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing x)) ∈ᵥ x := fun e => loop3 (self_s x) (self_s (sing x)) e
  obtain ⟨b,c,d,hd⟩ := h (sing (sing x))
  grind [smem,pmem]

theorem T50 : Larger (fun x : S => ∀ a, ∃ b, ∃ c, ∃ d, ((¬(x ∈ᵥ b) ∧ b ∈ᵥ c ∧ c ∈ᵥ a) ∨ (a ∈ᵥ d ∧ d ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨b,c,d,hd⟩ := h (sing (sing (sing x)))
  have lift : ∀ d, (sing (sing (sing x))) ∈ᵥ d → d ∈ᵥ x → False :=
    fun d hd dx => bad (transitive (n+3) hd dx)
  grind [smem,pmem]

theorem T51 : Larger (fun x : S => ∀ a, ∃ b, ∃ c, ∃ d, ((¬(x ∈ᵥ b) ∧ b ∈ᵥ c ∧ c ∈ᵥ a) ∨ (a ∈ᵥ x ∧ d ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  have bad : ¬(sing (sing (sing x))) ∈ᵥ x := fun e => loop4 (self_s x) (self_s (sing x)) (self_s (sing (sing x))) e
  obtain ⟨b,c,d,hd⟩ := h (sing (sing (sing x)))
  grind [smem,pmem]

theorem T52 : Larger (fun x : S => ∀ a, ∃ b, ∃ c, ∃ d, ((b ∈ᵥ a ∧ c ∈ᵥ b ∧ (¬(d ∈ᵥ b) ∨ ¬(d ∈ᵥ x))) ∨ a ∈ᵥ x)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  intro a
  by_cases ha : a ∈ᵥ x
  · exact ⟨zero,zero,zero,Or.inr ha⟩
  obtain ⟨b,c,ba,cb⟩ := descend (mem0 (n+2)) (mem1 (n+1)) ha
  exact ⟨b,c,x,Or.inl ⟨ba,cb,Or.inr (ir x)⟩⟩

theorem T53 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (¬(b = d) ∧ a ∈ᵥ d ∧ d ∈ᵥ x ∧ (¬(a ∈ᵥ x) ∨ ¬(c = d)))) := by
  apply bigger
  intro n h
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  intro b c
  obtain ⟨d,bd,ad,dx,z⟩ := ha b c
  have ax := transitive (n+3) ad dx
  exact ⟨d,bd,ad,ins.mpr (.inr dx),Or.inr (by grind)⟩

theorem T54 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (¬(b = d) ∧ d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(c ∈ᵥ a) ∨ ¬(c ∈ᵥ d)))) := by
  apply pos
  intro n
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair u v
  refine ⟨a,?_⟩
  intro b c
  obtain ⟨d,hd,hb⟩ := avoid_one ne b
  have iu := ir u
  have iv := ir v
  exact ⟨d,by grind [pmem]⟩

theorem T55 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (¬(b = d) ∧ d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(c ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply pos
  intro n
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair u v
  refine ⟨a,?_⟩
  intro b c
  obtain ⟨d,hd,hb⟩ := avoid_one ne b
  have iu := ir u
  have iv := ir v
  exact ⟨d,by grind [pmem]⟩

theorem T56 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (¬(b = d) ∧ d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(c ∈ᵥ d) ∨ ¬(x ∈ᵥ c)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := pair (sing x) (pair x zero)
  refine ⟨a,?_⟩
  intro b c
  obtain ⟨d,hd,hb,xd,low⟩ := choices (b:=b) (nz (S:=S) (n+1))
  have mm : d ∈ᵥ a := pmem.mpr hd
  exact ⟨d,by grind⟩

theorem T57 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ d ∈ᵥ x ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ x) ∨ d ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b zero
  grind

theorem T58 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ a ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ a) ∨ d ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b b
  grind

theorem T59 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ a ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c) ∨ d ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b a
  grind

theorem T60 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ a) ∨ d ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b b
  grind

theorem T61 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ b) ∨ d ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have init := self_s (zero : S)
  obtain ⟨t,ht⟩ := ha (sing zero) zero
  have good : t ∈ᵥ a ∧ x ∈ᵥ t := by grind
  obtain ⟨b,⟨ba,xb⟩,small⟩ := minimal (fun t => t ∈ᵥ a ∧ x ∈ᵥ t) t good
  obtain ⟨d,hd⟩ := ha b x
  have da : d ∈ᵥ a ∧ x ∈ᵥ d ∧ d ∈ᵥ b := by grind
  exact small d (.single da.2.2) ⟨da.1,da.2.1⟩

theorem T62 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ d) ∨ b ∈ᵥ c))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha zero zero
  obtain ⟨d,hd⟩ := ha b x
  obtain ⟨e,he⟩ := ha d x
  have cyc := @cycle S _
  grind [smem]

theorem T63 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ d) ∨ d ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b x
  grind

theorem T64 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c) ∨ b ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha zero zero
  obtain ⟨d,hd⟩ := ha b a
  obtain ⟨e,he⟩ := ha d a
  have cyc := @cycle S _
  grind [smem]

theorem T65 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c) ∨ d ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b a
  grind

theorem T66 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ x) ∨ ¬(b ∈ᵥ a) ∨ ¬(x ∈ᵥ c)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha zero zero
  obtain ⟨d,hd⟩ := ha b (sing x)
  obtain ⟨e,he⟩ := ha d (sing x)
  have cyc := @cycle S _
  grind [smem]

theorem T67 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ x ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha zero zero
  obtain ⟨d,hd⟩ := ha b a
  obtain ⟨e,he⟩ := ha d a
  have cyc := @cycle S _
  grind [smem]

theorem T68 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((d ∈ᵥ b ∧ x = b) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b a
  grind

theorem T69 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((d ∈ᵥ b ∧ x ∈ᵥ a) ∨ ¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b b
  grind

theorem T70 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((d ∈ᵥ b ∧ x ∈ᵥ a) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b a
  grind

theorem T71 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((d ∈ᵥ b ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b b
  grind

theorem T72 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((d ∈ᵥ b ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b a
  grind

theorem T73 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((d ∈ᵥ b ∧ x ∈ᵥ c) ∨ ¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b b
  grind

theorem T74 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((d ∈ᵥ b ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b b
  grind

theorem T75 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((d ∈ᵥ b ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b a
  grind

theorem T76 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((d ∈ᵥ x ∧ x = b) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha zero zero
  obtain ⟨d,hd⟩ := ha b a
  obtain ⟨e,he⟩ := ha d a
  have cyc := @cycle S _
  grind [smem]

theorem T77 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((d ∈ᵥ x ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha zero zero
  obtain ⟨d,hd⟩ := ha b a
  obtain ⟨e,he⟩ := ha d a
  have cyc := @cycle S _
  grind [smem]

theorem T78 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ (¬(a ∈ᵥ b) ∨ ¬(c ∈ᵥ a) ∨ ¬(x ∈ᵥ b) ∨ d ∈ᵥ c))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ta,_⟩ := ha zero zero
  obtain ⟨c,ca,sm⟩ := minMember ta
  obtain ⟨d,da,hb⟩ := ha (pair a x) c
  have u := fst_p a x
  have v := snd_p a x
  exact sm d da (by grind)

theorem T79 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ (¬(b = d) ∨ ¬(x = c)) ∧ (¬(b ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨d,da,e,k⟩ := ha zero x
  have h0 := self_s x
  have dh : zero ≠ d := by grind
  apply dh
  apply Frame.ext
  intro t
  obtain ⟨z,hz⟩ := ha t d
  have ne : ¬ t ∈ᵥ d := by grind
  exact iff_of_false (empty t) ne

theorem T80 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ (¬(b = d) ∨ ¬(x ∈ᵥ c)) ∧ (¬(b ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨d,da,e,k⟩ := ha zero (sing x)
  have h0 := self_s x
  have dh : zero ≠ d := by grind
  apply dh
  apply Frame.ext
  intro t
  obtain ⟨z,hz⟩ := ha t d
  have ne : ¬ t ∈ᵥ d := by grind
  exact iff_of_false (empty t) ne

theorem T81 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ (¬(b ∈ᵥ a) ∨ ¬(b ∈ᵥ c) ∨ ¬(x ∈ᵥ c) ∨ d ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : t ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b (pair b x)
  grind

theorem T82 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (x ∈ᵥ a ∧ ((¬(b = d) ∧ d ∈ᵥ c) ∨ ¬(b ∈ᵥ a) ∨ c ∈ᵥ a))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨a,xa,za,hs⟩ := closed_base x
  refine ⟨a,?_⟩
  intro b c
  by_cases ba : c ∈ᵥ a
  · exact ⟨zero,by grind⟩
  by_cases ca : b ∈ᵥ a
  · obtain ⟨d,db,ne⟩ := outside za hs ca ba
    exact ⟨d,by grind⟩
  obtain ⟨d,db,_⟩ := outside za hs za ba
  exact ⟨d,by grind⟩

theorem T83 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (x ∈ᵥ a ∧ ((d ∈ᵥ b ∧ (¬(c = d) ∨ ¬(c ∈ᵥ a))) ∨ b ∈ᵥ a))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨a,xa,za,hs⟩ := closed_base x
  refine ⟨a,?_⟩
  intro b c
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,by grind⟩
  by_cases ca : c ∈ᵥ a
  · obtain ⟨d,db,ne⟩ := outside za hs ca ba
    exact ⟨d,by grind⟩
  obtain ⟨d,db,_⟩ := outside za hs za ba
  exact ⟨d,by grind⟩

theorem T84 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (x ∈ᵥ a ∧ ((d ∈ᵥ b ∧ (¬(c = d) ∨ ¬(d ∈ᵥ a))) ∨ b ∈ᵥ a))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨a,xa,za,hs⟩ := closed_base x
  refine ⟨a,?_⟩
  intro b c
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,by grind⟩
  by_cases ca : c ∈ᵥ a
  · obtain ⟨d,db,ne⟩ := outside za hs ca ba
    exact ⟨d,by grind⟩
  obtain ⟨d,db,_⟩ := outside za hs za ba
  exact ⟨d,by grind⟩

theorem T85 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((¬(b = d) ∧ ¬(c ∈ᵥ d) ∧ d ∈ᵥ a ∧ x ∈ᵥ d) ∨ ¬(x ∈ᵥ c))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := pair (sing x) (pair x zero)
  refine ⟨a,?_⟩
  intro b c
  obtain ⟨d,hd,hb,xd,low⟩ := choices (b:=b) (nz (S:=S) (n+1))
  have mm : d ∈ᵥ a := pmem.mpr hd
  exact ⟨d,by grind⟩

theorem T86 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((b ∈ᵥ a ∧ x ∈ᵥ a) ∨ (d ∈ᵥ b ∧ (¬(c = d) ∨ ¬(c ∈ᵥ a))))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨a,xa,za,hs⟩ := closed_base x
  refine ⟨a,?_⟩
  intro b c
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,by grind⟩
  by_cases ca : c ∈ᵥ a
  · obtain ⟨d,db,ne⟩ := outside za hs ca ba
    exact ⟨d,by grind⟩
  obtain ⟨d,db,_⟩ := outside za hs za ba
  exact ⟨d,by grind⟩

theorem T87 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((b ∈ᵥ a ∧ x ∈ᵥ a) ∨ (d ∈ᵥ b ∧ (¬(c = d) ∨ ¬(d ∈ᵥ a))))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨a,xa,za,hs⟩ := closed_base x
  refine ⟨a,?_⟩
  intro b c
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,by grind⟩
  by_cases ca : c ∈ᵥ a
  · obtain ⟨d,db,ne⟩ := outside za hs ca ba
    exact ⟨d,by grind⟩
  obtain ⟨d,db,_⟩ := outside za hs za ba
  exact ⟨d,by grind⟩

theorem T88 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ d ∈ᵥ b) ∨ (x ∈ᵥ a ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ a))))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero zero
  have za : ¬zero ∈ᵥ (zero : S) := ir _
  have ta : x ∈ᵥ a := by grind [empty]
  obtain ⟨b,ba,small⟩ := minMember ta
  have zx : zero ∈ᵥ x := mem0 (n+2)
  have bp := fst_p b x
  have xp := snd_p b x
  obtain ⟨d,hd⟩ := ha b b
  grind

theorem T89 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ d ∈ᵥ x ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c))) ∨ x = b)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha zero zero
  obtain ⟨d,hd⟩ := ha b a
  obtain ⟨e,he⟩ := ha d a
  have cyc := @cycle S _
  grind [smem]

theorem T90 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ d ∈ᵥ x ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c))) ∨ x ∈ᵥ b)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha zero zero
  obtain ⟨d,hd⟩ := ha b a
  obtain ⟨e,he⟩ := ha d a
  have cyc := @cycle S _
  grind [smem]

theorem T91 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ d))) ∨ b ∈ᵥ c)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha zero zero
  obtain ⟨d,hd⟩ := ha b x
  obtain ⟨e,he⟩ := ha d x
  have cyc := @cycle S _
  grind [smem]

theorem T92 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c))) ∨ b ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha x zero
  obtain ⟨d,hd⟩ := ha b a
  obtain ⟨e,he⟩ := ha d a
  have cyc := @cycle S _
  grind [smem]

theorem T93 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c))) ∨ x = b)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have nx := nz (S:=S) (n+1)
  have self := ir x
  have xa := self_s x
  have e0 := empty x
  obtain ⟨b,hb⟩ := ha zero zero
  obtain ⟨d,hd⟩ := ha b a
  obtain ⟨e,he⟩ := ha d a
  have cyc := @cycle S _
  grind [smem]

theorem T94 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ d ∈ᵥ b)) ∨ ¬(c ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have init := self_s (zero : S)
  obtain ⟨t,ht⟩ := ha (sing zero) zero
  have good : t ∈ᵥ a ∧ x ∈ᵥ t := by grind
  obtain ⟨b,⟨ba,xb⟩,small⟩ := minimal (fun t => t ∈ᵥ a ∧ x ∈ᵥ t) t good
  obtain ⟨d,hd⟩ := ha b x
  have da : d ∈ᵥ a ∧ x ∈ᵥ d ∧ d ∈ᵥ b := by grind
  exact small d (.single da.2.2) ⟨da.1,da.2.1⟩

theorem T95 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ x ∈ᵥ a ∧ (¬(c = d) ∨ ¬(c ∈ᵥ a))) ∨ b ∈ᵥ a)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨a,xa,za,hs⟩ := closed_base x
  refine ⟨a,?_⟩
  intro b c
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,by grind⟩
  by_cases ca : c ∈ᵥ a
  · obtain ⟨d,db,ne⟩ := outside za hs ca ba
    exact ⟨d,by grind⟩
  obtain ⟨d,db,_⟩ := outside za hs za ba
  exact ⟨d,by grind⟩

theorem T96 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ x ∈ᵥ a ∧ (¬(c = d) ∨ ¬(d ∈ᵥ a))) ∨ b ∈ᵥ a)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨a,xa,za,hs⟩ := closed_base x
  refine ⟨a,?_⟩
  intro b c
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,by grind⟩
  by_cases ca : c ∈ᵥ a
  · obtain ⟨d,db,ne⟩ := outside za hs ca ba
    exact ⟨d,by grind⟩
  obtain ⟨d,db,_⟩ := outside za hs za ba
  exact ⟨d,by grind⟩

theorem T97 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(a ∈ᵥ c) ∨ ¬(b ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T98 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(a ∈ᵥ c) ∨ ¬(b ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ b ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T99 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(a ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ ¬(b ∈ᵥ c) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T100 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(a ∈ᵥ d) ∨ ¬(b ∈ᵥ c))) ∨ ¬(x ∈ᵥ c) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T101 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(a ∈ᵥ d) ∨ ¬(b ∈ᵥ c))) ∨ ¬(x ∈ᵥ c) ∨ b ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T102 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(a ∈ᵥ d) ∨ ¬(b ∈ᵥ c) ∨ ¬(x ∈ᵥ c))) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T103 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(a ∈ᵥ d) ∨ ¬(b ∈ᵥ c) ∨ ¬(x ∈ᵥ c))) ∨ b ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T104 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(a ∈ᵥ d) ∨ ¬(x ∈ᵥ c))) ∨ ¬(b ∈ᵥ c) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T105 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(a ∈ᵥ d) ∨ ¬(x ∈ᵥ c))) ∨ ¬(b ∈ᵥ c) ∨ b ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T106 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(b ∈ᵥ c) ∨ ¬(d ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T107 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(b ∈ᵥ c) ∨ ¬(x ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T108 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(b ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ ¬(a ∈ᵥ c) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T109 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(b ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ ¬(x ∈ᵥ c) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T110 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(d ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ ¬(a ∈ᵥ c) ∨ b ∈ᵥ c)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := pair d a
  have dc : d ∈ᵥ c := fst_p _ _
  have ac : a ∈ᵥ c := snd_p _ _
  have bc : ¬b ∈ᵥ c := by
    intro e
    have idb := ir b
    have idd := ir d
    have neq : b ≠ a := fun k => cycle db (k.symm ▸ ad)
    grind [pmem]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T111 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(d ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ ¬(b ∈ᵥ c) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T112 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ b ∧ (¬(x ∈ᵥ c) ∨ ¬(x ∈ᵥ d))) ∨ ¬(b ∈ᵥ c) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  let b := sing d
  have db : d ∈ᵥ b := self_s _
  have ad : a ∈ᵥ d := snd_p _ _
  have xd : x ∈ᵥ d := fst_p _ _
  have ba : ¬b ∈ᵥ a := fun e => loop3 db e ad
  have bx : ¬b ∈ᵥ x := fun e => loop3 db e xd
  let c := add x (triple a b d)
  have xc : x ∈ᵥ c := (insert_iff _ _ _).mpr (.inl rfl)
  have ac : a ∈ᵥ c := by simp [c,insert_iff,tm]
  have bc : b ∈ᵥ c := by simp [c,insert_iff,tm]
  have dc : d ∈ᵥ c := by simp [c,insert_iff,tm]
  obtain ⟨t,ht⟩ := ha b c
  grind [smem]

theorem T113 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (¬(b = c) ∧ c ∈ᵥ a ∧ x ∈ᵥ c ∧ (¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ a)))) := by
  apply pos
  intro n
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair u v
  refine ⟨a,?_⟩
  intro b
  obtain ⟨c,hc,hb⟩ := avoid_one ne b
  have iu := ir u
  have iv := ir v
  refine ⟨c,?_⟩
  intro d
  grind [pmem]

theorem T114 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (a ∈ᵥ x ∧ c ∈ᵥ a ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ x) ∨ b ∈ᵥ c))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero
  obtain ⟨ax,ta,_⟩ := ht zero
  obtain ⟨k,eq⟩ := numMember ax
  rw [eq] at ta
  obtain ⟨b,_,ba,last⟩ := hasMax k (fun _ : S => True) t trivial ta
  obtain ⟨c,hc⟩ := ha b
  obtain ⟨_,ca,extra⟩ := hc a
  refine last c trivial (eq ▸ ca) ?_
  grind

theorem T115 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (a ∈ᵥ x ∧ c ∈ᵥ a ∧ (¬(b ∈ᵥ d) ∨ ¬(d ∈ᵥ x) ∨ b ∈ᵥ c))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero
  obtain ⟨ax,ta,_⟩ := ht zero
  obtain ⟨k,eq⟩ := numMember ax
  rw [eq] at ta
  obtain ⟨b,_,ba,last⟩ := hasMax k (fun _ : S => True) t trivial ta
  obtain ⟨c,hc⟩ := ha b
  obtain ⟨_,ca,extra⟩ := hc a
  refine last c trivial (eq ▸ ca) ?_
  grind

theorem T116 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (c ∈ᵥ a ∧ c ∈ᵥ x ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ x) ∨ b ∈ᵥ c))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero
  obtain ⟨ta,tx,_⟩ := ht zero
  obtain ⟨b,ba,bx,last⟩ := hasMax (n+3) (fun i => i ∈ᵥ a) t ta tx
  obtain ⟨c,hc⟩ := ha b
  obtain ⟨ca,cx,z⟩ := hc b
  exact last c ca cx (by grind)

theorem T117 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (c ∈ᵥ a ∧ x ∈ᵥ c ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ b) ∨ c ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,ht⟩ := ha zero
  obtain ⟨ta,xt,_⟩ := ht zero
  obtain ⟨b,⟨ba,xb⟩,last⟩ := minimal (fun b => b ∈ᵥ a ∧ x ∈ᵥ b) t ⟨ta,xt⟩
  obtain ⟨c,hc⟩ := ha b
  obtain ⟨ca,xc,z⟩ := hc x
  exact last c (.single (by grind)) ⟨ca,xc⟩

theorem T118 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (c ∈ᵥ a ∧ x ∈ᵥ c ∧ (¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ b) ∨ x ∈ᵥ d))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc⟩ := ha (images a)
  have t := hc (sing c)
  have ca : c ∈ᵥ a := by grind
  have sc := self_s c
  have si := (images_iff _ _).mpr (show ∃ u, u ∈ᵥ a ∧ sing c = sing u from ⟨c,ca,rfl⟩)
  have bad := ir c
  grind [smem]

theorem T119 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit (sing x) succ
  have first := start_in (sing x) succ
  have seed := self_s x
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · refine ⟨succ b,?_⟩
    intro d
    have ba' := next_in ba
    have bs := step b
    have xb := chain ba x seed
    have xd : d ∈ᵥ a → x ∈ᵥ d := fun e => chain e x seed
    grind
  · refine ⟨sing x,?_⟩
    intro d
    grind

theorem T120 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit (sing x) succ
  have first := start_in (sing x) succ
  have seed := self_s x
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · refine ⟨succ b,?_⟩
    intro d
    have ba' := next_in ba
    have bs := step b
    have xb := chain ba x seed
    have xd : d ∈ᵥ a → x ∈ᵥ d := fun e => chain e x seed
    grind
  · refine ⟨sing x,?_⟩
    intro d
    grind

theorem T121 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (c ∈ᵥ a ∧ ((x ∈ᵥ b ∧ x ∈ᵥ c) ∨ ¬(d ∈ᵥ a) ∨ ¬(d ∈ᵥ b)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  have uniq : ∀ t, t ∈ᵥ a → x = t := by
    intro t ta
    obtain ⟨c,hc⟩ := ha (sing t)
    have tt := self_s t
    specialize hc t
    grind [smem]
  obtain ⟨t,ht⟩ := ha zero
  have ta := (ht t).1
  obtain ⟨c,hc⟩ := ha (sing t)
  have ca := (hc t).1
  have e := uniq c ca
  have tt := self_s t
  have bad := ir x
  specialize hc t
  grind

theorem T122 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (c ∈ᵥ a ∧ ((x ∈ᵥ c ∧ x ∈ᵥ d) ∨ ¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ b)))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc⟩ := ha (images a)
  have t := hc (sing c)
  have ca : c ∈ᵥ a := by grind
  have sc := self_s c
  have si := (images_iff _ _).mpr (show ∃ u, u ∈ᵥ a ∧ sing c = sing u from ⟨c,ca,rfl⟩)
  have bad := ir c
  grind [smem]

theorem T123 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (c ∈ᵥ a ∧ (¬(a ∈ᵥ b) ∨ ¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ d) ∨ c ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  have xd : x ∈ᵥ d := fst_p _ _
  have ad : a ∈ᵥ d := snd_p _ _
  let b := pair a d
  have ab : a ∈ᵥ b := fst_p _ _
  have db : d ∈ᵥ b := snd_p _ _
  obtain ⟨c,hc⟩ := ha b
  specialize hc d
  have ia := ir a
  have da := cycle ad
  grind [pmem]

theorem T124 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (c ∈ᵥ a ∧ (¬(c ∈ᵥ b) ∨ ¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ d) ∨ a ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  have xd : x ∈ᵥ d := fst_p _ _
  have ad : a ∈ᵥ d := snd_p _ _
  let b := add d a
  have db : d ∈ᵥ b := (insert_iff _ _ _).mpr (.inl rfl)
  have ab : ¬a ∈ᵥ b := by
    intro e
    have ia := ir a
    grind [insert_iff]
  obtain ⟨c,hc⟩ := ha b
  specialize hc d
  have cb : c ∈ᵥ a → c ∈ᵥ b := fun ca => (insert_iff _ _ _).mpr (.inr ca)
  grind

theorem T125 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (x ∈ᵥ a ∧ ((c ∈ᵥ b ∧ (¬(d ∈ᵥ a) ∨ ¬(x = c))) ∨ b ∈ᵥ a))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := triple x zero (sing x)
  have xa : x ∈ᵥ a := tm.mpr (.inl rfl)
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,fun _ => by grind⟩
  have ne : b ≠ zero := by grind [tm]
  have ns : b ≠ sing x := by grind [tm]
  obtain ⟨c,hb,hc⟩ := avoidX ne ns
  exact ⟨c,fun _ => by grind⟩

theorem T126 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, (x ∈ᵥ a ∧ ((c ∈ᵥ b ∧ (¬(d ∈ᵥ b) ∨ ¬(x = c))) ∨ b ∈ᵥ a))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := triple x zero (sing x)
  have xa : x ∈ᵥ a := tm.mpr (.inl rfl)
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,fun _ => by grind⟩
  have ne : b ≠ zero := by grind [tm]
  have ns : b ≠ sing x := by grind [tm]
  obtain ⟨c,hb,hc⟩ := avoidX ne ns
  exact ⟨c,fun _ => by grind⟩

theorem T127 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((a ∈ᵥ c ∧ (¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ d) ∨ c ∈ᵥ b)) ∨ ¬(a ∈ᵥ b))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨x,?_⟩
  intro b
  by_cases h : ∃ d, d ∈ᵥ b ∧ x ∈ᵥ d
  · obtain ⟨u,ub,xu⟩ := h
    exact ⟨u,fun _ => by grind⟩
  · have hx := self_s x
    exact ⟨sing x,fun _ => by grind⟩

theorem T128 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((b ∈ᵥ a ∧ x ∈ᵥ a) ∨ (c ∈ᵥ b ∧ (¬(d ∈ᵥ a) ∨ ¬(x = c))))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := triple x zero (sing x)
  have xa : x ∈ᵥ a := tm.mpr (.inl rfl)
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,fun _ => by grind⟩
  have ne : b ≠ zero := by grind [tm]
  have ns : b ≠ sing x := by grind [tm]
  obtain ⟨c,hb,hc⟩ := avoidX ne ns
  exact ⟨c,fun _ => by grind⟩

theorem T129 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((b ∈ᵥ a ∧ x ∈ᵥ a) ∨ (c ∈ᵥ b ∧ (¬(d ∈ᵥ b) ∨ ¬(x = c))))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := triple x zero (sing x)
  have xa : x ∈ᵥ a := tm.mpr (.inl rfl)
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,fun _ => by grind⟩
  have ne : b ≠ zero := by grind [tm]
  have ns : b ≠ sing x := by grind [tm]
  obtain ⟨c,hb,hc⟩ := avoidX ne ns
  exact ⟨c,fun _ => by grind⟩

theorem T130 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ a ∧ (¬(c ∈ᵥ b) ∨ ¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ d))) ∨ a ∈ᵥ b)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let d := pair x a
  have xd : x ∈ᵥ d := fst_p _ _
  have ad : a ∈ᵥ d := snd_p _ _
  let b := add d a
  have db : d ∈ᵥ b := (insert_iff _ _ _).mpr (.inl rfl)
  have ab : ¬a ∈ᵥ b := by
    intro e
    have ia := ir a
    grind [insert_iff]
  obtain ⟨c,hc⟩ := ha b
  specialize hc d
  have cb : c ∈ᵥ a → c ∈ᵥ b := fun ca => (insert_iff _ _ _).mpr (.inr ca)
  grind

theorem T131 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ b ∧ x ∈ᵥ a ∧ (¬(d ∈ᵥ a) ∨ ¬(x = c))) ∨ b ∈ᵥ a)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := triple x zero (sing x)
  have xa : x ∈ᵥ a := tm.mpr (.inl rfl)
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,fun _ => by grind⟩
  have ne : b ≠ zero := by grind [tm]
  have ns : b ≠ sing x := by grind [tm]
  obtain ⟨c,hb,hc⟩ := avoidX ne ns
  exact ⟨c,fun _ => by grind⟩

theorem T132 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ b ∧ x ∈ᵥ a ∧ (¬(d ∈ᵥ b) ∨ ¬(x = c))) ∨ b ∈ᵥ a)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := triple x zero (sing x)
  have xa : x ∈ᵥ a := tm.mpr (.inl rfl)
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,fun _ => by grind⟩
  have ne : b ≠ zero := by grind [tm]
  have ns : b ≠ sing x := by grind [tm]
  obtain ⟨c,hb,hc⟩ := avoidX ne ns
  exact ⟨c,fun _ => by grind⟩

theorem T133 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ b ∧ (¬(a ∈ᵥ d) ∨ ¬(d ∈ᵥ b) ∨ x ∈ᵥ c)) ∨ ¬(x ∈ᵥ b))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨x,?_⟩
  intro b
  by_cases h : ∃ d, d ∈ᵥ b ∧ x ∈ᵥ d
  · obtain ⟨u,ub,xu⟩ := h
    exact ⟨u,fun _ => by grind⟩
  · exact ⟨x,fun _ => by grind⟩

theorem T134 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ b ∧ (¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ d) ∨ a ∈ᵥ c)) ∨ ¬(a ∈ᵥ b))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨x,?_⟩
  intro b
  by_cases h : ∃ d, d ∈ᵥ b ∧ x ∈ᵥ d
  · obtain ⟨u,ub,xu⟩ := h
    exact ⟨u,fun _ => by grind⟩
  · exact ⟨x,fun _ => by grind⟩

theorem T135 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((x ∈ᵥ c ∧ (¬(a ∈ᵥ d) ∨ ¬(d ∈ᵥ b) ∨ c ∈ᵥ b)) ∨ ¬(x ∈ᵥ b))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨x,?_⟩
  intro b
  by_cases h : ∃ d, d ∈ᵥ b ∧ x ∈ᵥ d
  · obtain ⟨u,ub,xu⟩ := h
    exact ⟨u,fun _ => by grind⟩
  · have hx := self_s x
    exact ⟨sing x,fun _ => by grind⟩

theorem T136 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (¬(b = c) ∧ ¬(b ∈ᵥ c) ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T137 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (¬(b = c) ∧ ¬(x ∈ᵥ c) ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T138 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (¬(b = c) ∧ ¬(x ∈ᵥ d) ∧ c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ c)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨v,sing v,by grind [pmem,smem]⟩
  · exact ⟨u,sing u,by grind [pmem,smem]⟩

theorem T139 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (¬(b ∈ᵥ c) ∧ ¬(d ∈ᵥ a) ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T140 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (¬(b ∈ᵥ c) ∧ ¬(x ∈ᵥ a) ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T141 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (¬(b ∈ᵥ c) ∧ ¬(x ∈ᵥ c) ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T142 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ c ∈ᵥ d ∧ x ∈ᵥ a ∧ (¬(b ∈ᵥ a) ∨ d ∈ᵥ a))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨sing b,sing (sing b),by grind⟩

theorem T143 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ d ∈ᵥ a ∧ x ∈ᵥ a ∧ (¬(b ∈ᵥ a) ∨ c ∈ᵥ d))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨sing b,init,by grind⟩

theorem T144 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ d ∈ᵥ a ∧ x ∈ᵥ c ∧ (¬(b ∈ᵥ a) ∨ c ∈ᵥ d))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨pair b x,init,by grind⟩

theorem T145 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ c ∈ᵥ d))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨sing b,init,by grind⟩

theorem T146 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ d ∈ᵥ a ∧ ((c = d ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ b,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨sing b,init,by grind⟩

theorem T147 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ d ∈ᵥ a ∧ ((c ∈ᵥ a ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨sing b,init,by grind⟩

theorem T148 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ d ∈ᵥ a ∧ ((c ∈ᵥ d ∧ x ∈ᵥ a) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨sing b,init,by grind⟩

theorem T149 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ d ∈ᵥ a ∧ ((c ∈ᵥ d ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨sing b,init,by grind⟩

theorem T150 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ d ∈ᵥ a ∧ ((c ∈ᵥ d ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨sing b,init,by grind⟩

theorem T151 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ x ∈ᵥ a ∧ ((c ∈ᵥ a ∧ d ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,zero,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨sing b,init,by grind⟩

theorem T152 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ x ∈ᵥ a ∧ ((c ∈ᵥ d ∧ d ∈ᵥ a) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨sing b,sing (sing b),by grind⟩

theorem T153 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ a ∧ ((b ∈ᵥ c ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T154 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ a ∧ ((c ∈ᵥ d ∧ x = b) ∨ ¬(b ∈ᵥ a)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,d,ba,da,t⟩ := ha zero
  obtain ⟨c,e,ca,ea,w⟩ := ha b
  obtain ⟨_,_,hc⟩ := ha c
  obtain ⟨_,_,he⟩ := ha e
  have xx := ir x
  grind

theorem T155 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ a ∧ (¬(d ∈ᵥ b) ∨ a ∈ᵥ b))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T156 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ c ∧ (¬(b ∈ᵥ a) ∨ b ∈ᵥ d))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let q := pair x (sing x)
  let a := orbit q succ
  have qa : q ∈ᵥ a := start_in _ _
  have xq : x ∈ᵥ q := fst_p _ _
  have sq : sing x ∈ᵥ q := snd_p _ _
  have xs := self_s x
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have h1 := next_in h
    have h2 := next_in h1
    have n1 := step b
    have n2 := step (succ b)
    have e1 := chain h x xq
    have e2 := chain h1 x xq
    have e3 := chain h2 x xq
    exact ⟨succ (succ b),succ b,by grind⟩
  · exact ⟨q,sing x,by grind⟩

theorem T157 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ c ∧ (¬(d ∈ᵥ b) ∨ a ∈ᵥ b))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T158 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ b ∈ᵥ d))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let q := pair x (sing x)
  let a := orbit q succ
  have qa : q ∈ᵥ a := start_in _ _
  have xq : x ∈ᵥ q := fst_p _ _
  have sq : sing x ∈ᵥ q := snd_p _ _
  have xs := self_s x
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have h1 := next_in h
    have h2 := next_in h1
    have n1 := step b
    have n2 := step (succ b)
    have e1 := chain h x xq
    have e2 := chain h1 x xq
    have e3 := chain h2 x xq
    exact ⟨succ (succ b),succ b,by grind⟩
  · exact ⟨q,sing x,by grind⟩

theorem T159 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ c) ∨ b ∈ᵥ x))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T160 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ c) ∨ d ∈ᵥ b))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T161 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ c) ∨ x = b))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T162 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d ∧ (¬(d ∈ᵥ b) ∨ a ∈ᵥ b))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T163 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d ∧ (¬(d ∈ᵥ b) ∨ x ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let b := remove (join a) (sing x)
  have xb : ¬x ∈ᵥ b := fun e => ((remove_iff _ _ _).mp e).2 (self_s _)
  obtain ⟨c,d,t⟩ := ha b
  have f : ∀ u v, u ∈ᵥ v → v ∈ᵥ a → x ∈ᵥ u → u ∈ᵥ b := by
    intro u v uv va xu
    apply (remove_iff _ _ _).mpr
    have xx := ir x
    exact ⟨(join_iff _ _).mpr ⟨v,va,uv⟩,by grind [smem]⟩
  have t1 := f c d
  have t2 := f d c
  grind

theorem T164 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((a ∈ᵥ b ∧ x = c) ∨ ¬(d ∈ᵥ b)))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T165 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((a ∈ᵥ b ∧ x = d) ∨ ¬(d ∈ᵥ b)))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T166 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((a ∈ᵥ b ∧ x ∈ᵥ a) ∨ ¬(d ∈ᵥ b)))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T167 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((a ∈ᵥ b ∧ x ∈ᵥ b) ∨ ¬(d ∈ᵥ b)))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T168 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((a ∈ᵥ b ∧ x ∈ᵥ c) ∨ ¬(d ∈ᵥ b)))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T169 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((a ∈ᵥ b ∧ x ∈ᵥ d) ∨ ¬(d ∈ᵥ b)))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T170 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((b ∈ᵥ d ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let q := pair x (sing x)
  let a := orbit q succ
  have qa : q ∈ᵥ a := start_in _ _
  have xq : x ∈ᵥ q := fst_p _ _
  have sq : sing x ∈ᵥ q := snd_p _ _
  have xs := self_s x
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have h1 := next_in h
    have h2 := next_in h1
    have n1 := step b
    have n2 := step (succ b)
    have e1 := chain h x xq
    have e2 := chain h1 x xq
    have e3 := chain h2 x xq
    exact ⟨succ (succ b),succ b,by grind⟩
  · exact ⟨q,sing x,by grind⟩

theorem T171 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((b ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let q := pair x (sing x)
  let a := orbit q succ
  have qa : q ∈ᵥ a := start_in _ _
  have xq : x ∈ᵥ q := fst_p _ _
  have sq : sing x ∈ᵥ q := snd_p _ _
  have xs := self_s x
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have h1 := next_in h
    have h2 := next_in h1
    have n1 := step b
    have n2 := step (succ b)
    have e1 := chain h x xq
    have e2 := chain h1 x xq
    have e3 := chain h2 x xq
    exact ⟨succ (succ b),succ b,by grind⟩
  · exact ⟨q,sing x,by grind⟩

theorem T172 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ x ∧ x ∈ᵥ c ∧ (¬(c ∈ᵥ b) ∨ d ∈ᵥ b))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let b := remove a x
  obtain ⟨c,d,t⟩ := ha b
  have e : c ∈ᵥ a → x ∈ᵥ c → c ∈ᵥ b := fun ca xc =>
    (remove_iff _ _ _).mpr ⟨ca,cycle xc⟩
  have clash : d ∈ᵥ b → ¬d ∈ᵥ x := fun d' => ((remove_iff _ _ _).mp d').2
  grind

theorem T173 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,zero,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T174 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ x ∈ᵥ a ∧ ((b ∈ᵥ d ∧ d ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ (succ b),succ b,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T175 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ x ∈ᵥ c ∧ ((b ∈ᵥ d ∧ d ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ (succ b),succ b,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T176 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ x ∈ᵥ c ∧ ((d ∈ᵥ b ∧ d ∈ᵥ x) ∨ ¬(c ∈ᵥ b)))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let b := remove a x
  obtain ⟨c,d,t⟩ := ha b
  have e : c ∈ᵥ a → x ∈ᵥ c → c ∈ᵥ b := fun ca xc =>
    (remove_iff _ _ _).mpr ⟨ca,cycle xc⟩
  have clash : d ∈ᵥ b → ¬d ∈ᵥ x := fun d' => ((remove_iff _ _ _).mp d').2
  grind

theorem T177 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ a ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T178 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ b ∧ x ∈ᵥ a) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,zero,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T179 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ d ∧ c = d ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ b,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T180 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ d ∧ d ∈ᵥ c ∧ x ∈ᵥ a) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ (succ b),succ b,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T181 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ d ∧ d ∈ᵥ c ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ (succ b),succ b,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T182 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ d ∧ d ∈ᵥ c ∧ x ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ (succ b),succ b,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T183 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ d ∧ d ∈ᵥ c ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ (succ b),succ b,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T184 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((¬(a ∈ᵥ c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ b ∈ᵥ a))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨s,t,hx⟩ := ha x
  have ix := ir x
  let v := sing a
  let u := sing v
  let b := sing u
  obtain ⟨c,d,z⟩ := ha b
  have av : a ∈ᵥ v := self_s _
  have vu : v ∈ᵥ u := self_s _
  have ub : u ∈ᵥ b := self_s _
  have ba := loop4 av vu ub
  have bx : x ∈ᵥ a → ¬b ∈ᵥ x := fun ax y => loop5 ax av vu ub y
  have nc : c ∈ᵥ d → d ∈ᵥ b → a ∈ᵥ c := by grind [smem]
  grind

theorem T185 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((¬(a ∈ᵥ c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ b ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨s,t,hx⟩ := ha x
  have ix := ir x
  let v := sing a
  let u := sing v
  let b := sing u
  obtain ⟨c,d,z⟩ := ha b
  have av : a ∈ᵥ v := self_s _
  have vu : v ∈ᵥ u := self_s _
  have ub : u ∈ᵥ b := self_s _
  have ba := loop4 av vu ub
  have bx : x ∈ᵥ a → ¬b ∈ᵥ x := fun ax y => loop5 ax av vu ub y
  have nc : c ∈ᵥ d → d ∈ᵥ b → a ∈ᵥ c := by grind [smem]
  grind

theorem T186 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((¬(c ∈ᵥ b) ∧ c ∈ᵥ d ∧ d ∈ᵥ a) ∨ a ∈ᵥ b))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T187 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((¬(x = c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ b ∈ᵥ a))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := add x (power (power (sing x)))
  have xa : x ∈ᵥ a := (insert_iff _ _ _).mpr (.inl rfl)
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,zero,by grind⟩
  have need : ∃ c d, x ≠ c ∧ c ∈ᵥ d ∧ d ∈ᵥ b := by
    apply Classical.byContradiction
    intro h
    apply ba
    apply (insert_iff _ _ _).mpr
    right
    apply (pow_iff _ _).mpr
    intro d db
    apply (pow_iff _ _).mpr
    intro c cd
    exact smem.mpr (Classical.byContradiction fun ne => h ⟨c,d,Ne.symm ne,cd,db⟩)
  obtain ⟨c,d,w⟩ := need
  exact ⟨c,d,by grind⟩

theorem T188 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(a ∈ᵥ c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ (b ∈ᵥ a ∧ x ∈ᵥ a))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨s,t,hx⟩ := ha x
  have ix := ir x
  let v := sing a
  let u := sing v
  let b := sing u
  obtain ⟨c,d,z⟩ := ha b
  have av : a ∈ᵥ v := self_s _
  have vu : v ∈ᵥ u := self_s _
  have ub : u ∈ᵥ b := self_s _
  have ba := loop4 av vu ub
  have bx : x ∈ᵥ a → ¬b ∈ᵥ x := fun ax y => loop5 ax av vu ub y
  have nc : c ∈ᵥ d → d ∈ᵥ b → a ∈ᵥ c := by grind [smem]
  grind

theorem T189 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(a ∈ᵥ c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ (b ∈ᵥ x ∧ x ∈ᵥ a))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨s,t,hx⟩ := ha x
  have ix := ir x
  let v := sing a
  let u := sing v
  let b := sing u
  obtain ⟨c,d,z⟩ := ha b
  have av : a ∈ᵥ v := self_s _
  have vu : v ∈ᵥ u := self_s _
  have ub : u ∈ᵥ b := self_s _
  have ba := loop4 av vu ub
  have bx : x ∈ᵥ a → ¬b ∈ᵥ x := fun ax y => loop5 ax av vu ub y
  have nc : c ∈ᵥ d → d ∈ᵥ b → a ∈ᵥ c := by grind [smem]
  grind

theorem T190 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(a ∈ᵥ c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b ∧ x ∈ᵥ a) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨s,t,hx⟩ := ha x
  have ix := ir x
  let v := sing a
  let u := sing v
  let b := sing u
  obtain ⟨c,d,z⟩ := ha b
  have av : a ∈ᵥ v := self_s _
  have vu : v ∈ᵥ u := self_s _
  have ub : u ∈ᵥ b := self_s _
  have ba := loop4 av vu ub
  have bx : x ∈ᵥ a → ¬b ∈ᵥ x := fun ax y => loop5 ax av vu ub y
  have nc : c ∈ᵥ d → d ∈ᵥ b → a ∈ᵥ c := by grind [smem]
  grind

theorem T191 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(a ∈ᵥ c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b ∧ x ∈ᵥ a) ∨ b ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨s,t,hx⟩ := ha x
  have ix := ir x
  let v := sing a
  let u := sing v
  let b := sing u
  obtain ⟨c,d,z⟩ := ha b
  have av : a ∈ᵥ v := self_s _
  have vu : v ∈ᵥ u := self_s _
  have ub : u ∈ᵥ b := self_s _
  have ba := loop4 av vu ub
  have bx : x ∈ᵥ a → ¬b ∈ᵥ x := fun ax y => loop5 ax av vu ub y
  have nc : c ∈ᵥ d → d ∈ᵥ b → a ∈ᵥ c := by grind [smem]
  grind

theorem T192 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(b ∈ᵥ a) ∧ c ∈ᵥ a) ∨ (b ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ b))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := sing x
  have jx : x ∈ᵥ init := self_s _
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ b,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T193 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(b ∈ᵥ a) ∧ c ∈ᵥ a ∧ x ∈ᵥ c) ∨ (b ∈ᵥ d ∧ d ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,d,hc⟩ := ha x
  have cx : c ∈ᵥ a ∧ x ∈ᵥ c := by
    have bad := @cycle S _
    grind
  obtain ⟨e,f,w⟩ := ha c
  have ef : c ∈ᵥ f ∧ f ∈ᵥ x := by grind
  exact loop3 cx.2 ef.1 ef.2

theorem T194 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(b ∈ᵥ a) ∧ x ∈ᵥ a) ∨ (b ∈ᵥ c ∧ c ∈ᵥ a ∧ d ∈ᵥ b))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,zero,by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T195 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(b ∈ᵥ a) ∧ x ∈ᵥ a) ∨ (b ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let init := x
  have jx : zero ∈ᵥ init := mem0 (n+2)
  let a := orbit init succ
  have h0 : init ∈ᵥ a := start_in _ _
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · have x1 := chain h _ jx
    have s1 := next_in h
    have s2 := next_in s1
    have e1 := step b
    have e2 := step (succ b)
    have z1 := chain s1 _ jx
    have z2 := chain s2 _ jx
    exact ⟨succ b,succ (succ b),by grind⟩
  · have e1 := self_s b
    have e2 := self_s (sing b)
    have s1 := fst_p b x
    have s2 := snd_p b x
    exact ⟨init,init,by grind⟩

theorem T196 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(b ∈ᵥ c) ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d) ∨ a = b)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T197 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(b ∈ᵥ c) ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d) ∨ a ∈ᵥ b)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T198 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(b ∈ᵥ c) ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d) ∨ b ∈ᵥ x)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T199 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(b ∈ᵥ c) ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d) ∨ x = b)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  obtain ⟨u,v,ne,xu,xv,uv,vu⟩ := twoIncomparable (S:=S) n
  let a := pair (sing u) (sing v)
  refine ⟨a,?_⟩
  intro b
  have xs : x ≠ sing u := not_single (n+1) _
  have xt : x ≠ sing v := not_single (n+1) _
  have xu' : x ≠ u := fun eq => ir _ (eq ▸ xu)
  have xv' : x ≠ v := fun eq => ir _ (eq ▸ xv)
  have uu := apart u
  have vv := apart v
  by_cases test : b = u ∨ b = sing u
  · exact ⟨sing v,v,by grind [pmem,smem]⟩
  · exact ⟨sing u,u,by grind [pmem,smem]⟩

theorem T200 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(c ∈ᵥ b) ∧ c ∈ᵥ a ∧ x ∈ᵥ c) ∨ (d ∈ᵥ b ∧ d ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let b := remove a x
  obtain ⟨c,d,t⟩ := ha b
  have e : c ∈ᵥ a → x ∈ᵥ c → c ∈ᵥ b := fun ca xc =>
    (remove_iff _ _ _).mpr ⟨ca,cycle xc⟩
  have clash : d ∈ᵥ b → ¬d ∈ᵥ x := fun d' => ((remove_iff _ _ _).mp d').2
  grind

theorem T201 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(c ∈ᵥ b) ∧ c ∈ᵥ d ∧ d ∈ᵥ a) ∨ (a ∈ᵥ b ∧ x ∈ᵥ a))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T202 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(c ∈ᵥ b) ∧ c ∈ᵥ d ∧ d ∈ᵥ a) ∨ (a ∈ᵥ b ∧ x ∈ᵥ b))) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T203 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(c ∈ᵥ b) ∧ c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ a) ∨ a ∈ᵥ b)) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T204 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(c ∈ᵥ b) ∧ c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ c) ∨ a ∈ᵥ b)) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T205 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(c ∈ᵥ b) ∧ c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ c) ∨ x ∈ᵥ b)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let b := remove (join a) (sing x)
  have xb : ¬x ∈ᵥ b := fun e => ((remove_iff _ _ _).mp e).2 (self_s _)
  obtain ⟨c,d,t⟩ := ha b
  have f : ∀ u v, u ∈ᵥ v → v ∈ᵥ a → x ∈ᵥ u → u ∈ᵥ b := by
    intro u v uv va xu
    apply (remove_iff _ _ _).mpr
    have xx := ir x
    exact ⟨(join_iff _ _).mpr ⟨v,va,uv⟩,by grind [smem]⟩
  have t1 := f c d
  have t2 := f d c
  grind

theorem T206 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(c ∈ᵥ b) ∧ c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ d) ∨ a ∈ᵥ b)) := by
  apply neg
  intro n h
  obtain ⟨a,ha⟩ := h
  let b := join a
  have sub : ∀ c d, c ∈ᵥ a → d ∈ᵥ c → d ∈ᵥ b :=
    fun c d ca dc => (join_iff _ _).mpr ⟨c,ca,dc⟩
  have ab : ¬a ∈ᵥ b := by
    intro e
    obtain ⟨y,ya,ay⟩ := (join_iff _ _).mp e
    exact cycle ya ay
  obtain ⟨c,d,t⟩ := ha b
  have f := sub c d
  have g := sub d c
  grind

theorem T207 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(x = c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ (a ∈ᵥ x ∧ b ∈ᵥ a))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let u := sing x
  let b := sing u
  have xu : x ∈ᵥ u := self_s _
  have ub : u ∈ᵥ b := self_s _
  have bx := cycle xu
  have nb := loop3 xu ub
  have conflict : b ∈ᵥ a → ¬a ∈ᵥ x := fun ba ax => loop4 xu ub ba ax
  obtain ⟨c,d,hc⟩ := ha b
  have eq : c ∈ᵥ d → d ∈ᵥ b → x = c := by grind [smem]
  grind

theorem T208 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(x = c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ (a ∈ᵥ x ∧ b ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let u := sing x
  let b := sing u
  have xu : x ∈ᵥ u := self_s _
  have ub : u ∈ᵥ b := self_s _
  have bx := cycle xu
  have nb := loop3 xu ub
  have conflict : b ∈ᵥ a → ¬a ∈ᵥ x := fun ba ax => loop4 xu ub ba ax
  obtain ⟨c,d,hc⟩ := ha b
  have eq : c ∈ᵥ d → d ∈ᵥ b → x = c := by grind [smem]
  grind

theorem T209 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(x = c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ (b ∈ᵥ a ∧ b ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let u := sing x
  let b := sing u
  have xu : x ∈ᵥ u := self_s _
  have ub : u ∈ᵥ b := self_s _
  have bx := cycle xu
  have nb := loop3 xu ub
  have conflict : b ∈ᵥ a → ¬a ∈ᵥ x := fun ba ax => loop4 xu ub ba ax
  obtain ⟨c,d,hc⟩ := ha b
  have eq : c ∈ᵥ d → d ∈ᵥ b → x = c := by grind [smem]
  grind

theorem T210 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(x = c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ (b ∈ᵥ a ∧ x ∈ᵥ a))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := add x (power (power (sing x)))
  have xa : x ∈ᵥ a := (insert_iff _ _ _).mpr (.inl rfl)
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,zero,by grind⟩
  have need : ∃ c d, x ≠ c ∧ c ∈ᵥ d ∧ d ∈ᵥ b := by
    apply Classical.byContradiction
    intro h
    apply ba
    apply (insert_iff _ _ _).mpr
    right
    apply (pow_iff _ _).mpr
    intro d db
    apply (pow_iff _ _).mpr
    intro c cd
    exact smem.mpr (Classical.byContradiction fun ne => h ⟨c,d,Ne.symm ne,cd,db⟩)
  obtain ⟨c,d,w⟩ := need
  exact ⟨c,d,by grind⟩

theorem T211 [Extra S] : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(x = c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b ∧ x ∈ᵥ a) ∨ b ∈ᵥ a)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := add x (power (power (sing x)))
  have xa : x ∈ᵥ a := (insert_iff _ _ _).mpr (.inl rfl)
  refine ⟨a,?_⟩
  intro b
  by_cases ba : b ∈ᵥ a
  · exact ⟨zero,zero,by grind⟩
  have need : ∃ c d, x ≠ c ∧ c ∈ᵥ d ∧ d ∈ᵥ b := by
    apply Classical.byContradiction
    intro h
    apply ba
    apply (insert_iff _ _ _).mpr
    right
    apply (pow_iff _ _).mpr
    intro d db
    apply (pow_iff _ _).mpr
    intro c cd
    exact smem.mpr (Classical.byContradiction fun ne => h ⟨c,d,Ne.symm ne,cd,db⟩)
  obtain ⟨c,d,w⟩ := need
  exact ⟨c,d,by grind⟩

theorem T212 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((¬(x ∈ᵥ c) ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∨ (b ∈ᵥ a ∧ b ∈ᵥ x))) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let u := sing x
  let v := sing u
  let b := sing v
  obtain ⟨c,d,hc⟩ := ha b
  have bad : ¬b ∈ᵥ x := fun e => loop4 (self_s x) (self_s u) (self_s v) e
  have xb : c ∈ᵥ d → d ∈ᵥ b → x ∈ᵥ c := by grind [smem]
  grind

theorem T213 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ b ∧ d ∈ᵥ c ∧ (¬(a ∈ᵥ d) ∨ ¬(x ∈ᵥ d))) ∨ b ∈ᵥ a)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let u := pair a x
  let v := sing u
  let b := sing v
  have uv : u ∈ᵥ v := self_s _
  have vb : v ∈ᵥ b := self_s _
  have ba := loop4 (fst_p a x) uv vb
  have bx := loop4 (snd_p a x) uv vb
  obtain ⟨c,d,w⟩ := ha b
  have ne : c ∈ᵥ b → d ∈ᵥ c → a ∈ᵥ d ∧ x ∈ᵥ d := by grind [pmem,smem]
  grind

theorem T214 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, ((c ∈ᵥ b ∧ d ∈ᵥ c ∧ (¬(a ∈ᵥ d) ∨ ¬(x ∈ᵥ d))) ∨ b ∈ᵥ x)) := by
  apply neg
  intro n h
  let x : S := num (n+3)
  obtain ⟨a,ha⟩ := h
  let u := pair a x
  let v := sing u
  let b := sing v
  have uv : u ∈ᵥ v := self_s _
  have vb : v ∈ᵥ b := self_s _
  have ba := loop4 (fst_p a x) uv vb
  have bx := loop4 (snd_p a x) uv vb
  obtain ⟨c,d,w⟩ := ha b
  have ne : c ∈ᵥ b → d ∈ᵥ c → a ∈ᵥ d ∧ x ∈ᵥ d := by grind [pmem,smem]
  grind

theorem T215 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (¬(c = d) ∧ ¬(x ∈ᵥ d) ∧ a ∈ᵥ d ∧ d ∈ᵥ b ∧ x ∈ᵥ a)) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := sing x
  let u := sing a
  let v := pair a zero
  have ne : u ≠ v := by
    intro e
    have zu : zero ∈ᵥ u := e.symm ▸ snd_p a zero
    exact empty x ((smem.mp zu).symm ▸ self_s x)
  have nx : x ≠ a := apart x
  have nzx : x ≠ zero := nz (n+1)
  refine ⟨a,pair u v,?_⟩
  intro c
  obtain ⟨d,hd,cd⟩ := avoid_one ne c
  exact ⟨d,by grind [smem,pmem]⟩

theorem T216 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (a ∈ᵥ b ∧ c ∈ᵥ d ∧ ((d ∈ᵥ b ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ b)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let y := sing x
  let a := orbit y succ
  have start := start_in y succ
  have zeroIn : zero ∈ᵥ x := mem0 (n+2)
  have xs := self_s x
  refine ⟨sing x,a,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have sc := next_in h
    have e := step c
    have pr := chain h _ xs
    exact ⟨succ c,by grind⟩
  · have e := step c
    exact ⟨succ c,by grind⟩

theorem T217 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (a ∈ᵥ b ∧ d ∈ᵥ b ∧ ((c ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ b)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let y := sing x
  let a := orbit y succ
  have start := start_in y succ
  have zeroIn : zero ∈ᵥ x := mem0 (n+2)
  have xs := self_s x
  refine ⟨sing x,a,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have sc := next_in h
    have e := step c
    have pr := chain h _ xs
    exact ⟨succ c,by grind⟩
  · have e := step c
    exact ⟨y,by grind⟩

theorem T218 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (c ∈ᵥ d ∧ x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let y := x
  let a := orbit y succ
  have start := start_in y succ
  have zeroIn : zero ∈ᵥ x := mem0 (n+2)
  have xs := self_s x
  refine ⟨a,zero,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have sc := next_in h
    have e := step c
    have pr := chain h _ zeroIn
    exact ⟨succ c,by grind⟩
  · have e := step c
    exact ⟨succ c,by grind⟩

theorem T219 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let y := x
  let a := orbit y succ
  have start := start_in y succ
  have zeroIn : zero ∈ᵥ x := mem0 (n+2)
  have xs := self_s x
  refine ⟨a,zero,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have sc := next_in h
    have e := step c
    have pr := chain h _ zeroIn
    exact ⟨succ c,by grind⟩
  · have e := step c
    exact ⟨y,by grind⟩

theorem T220 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ a ∧ c ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let y := sing x
  let a := orbit y succ
  have start := start_in y succ
  have zeroIn : zero ∈ᵥ x := mem0 (n+2)
  have xs := self_s x
  refine ⟨a,sing x,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have sc := next_in h
    have e := step c
    have pr := chain h _ xs
    exact ⟨succ c,by grind⟩
  · have e := step c
    exact ⟨y,by grind⟩

theorem T221 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d ∧ x ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let y := x
  let a := orbit y succ
  have start := start_in y succ
  have zeroIn : zero ∈ᵥ x := mem0 (n+2)
  have xs := self_s x
  refine ⟨a,zero,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have sc := next_in h
    have e := step c
    have pr := chain h _ zeroIn
    exact ⟨succ c,by grind⟩
  · have e := step c
    exact ⟨y,by grind⟩

theorem T222 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, ((¬(c ∈ᵥ a) ∧ b ∈ᵥ a) ∨ (c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ c))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let y := sing x
  let a := orbit y succ
  have start := start_in y succ
  have zeroIn : zero ∈ᵥ x := mem0 (n+2)
  have xs := self_s x
  refine ⟨a,sing x,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have sc := next_in h
    have e := step c
    have pr := chain h _ xs
    exact ⟨succ c,by grind⟩
  · have e := step c
    exact ⟨y,by grind⟩

theorem T223 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, ((¬(c ∈ᵥ a) ∧ x ∈ᵥ a) ∨ (b ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let y := x
  let a := orbit y succ
  have start := start_in y succ
  have zeroIn : zero ∈ᵥ x := mem0 (n+2)
  have xs := self_s x
  refine ⟨a,zero,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have sc := next_in h
    have e := step c
    have pr := chain h _ zeroIn
    exact ⟨succ c,by grind⟩
  · have e := step c
    exact ⟨y,by grind⟩

theorem T300 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ a ∧ d ∈ᵥ b ∧ x ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · refine ⟨succ b,zero,init,Or.inl ?_⟩
    have z := chain h _ zx
    have n1 := next_in h
    have n2 := next_in n1
    have xb := reaches_seed h
    have yb := step b
    have yc := step (succ b)
    have zc : zero ∈ᵥ succ b := ins.mpr (.inr z)
    have db : b ∈ᵥ succ (succ b) := ins.mpr (.inr yb)
    have dc : x ∈ᵥ succ (succ b) := ins.mpr (.inr xb)
    grind
  · exact ⟨zero,zero,init,Or.inr h⟩

theorem T301 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · refine ⟨succ b,succ (succ b),init,Or.inl ?_⟩
    have z := chain h _ zx
    have n1 := next_in h
    have n2 := next_in n1
    have xb := reaches_seed h
    have yb := step b
    have yc := step (succ b)
    have zc : zero ∈ᵥ succ b := ins.mpr (.inr z)
    have db : b ∈ᵥ succ (succ b) := ins.mpr (.inr yb)
    have dc : x ∈ᵥ succ (succ b) := ins.mpr (.inr xb)
    grind
  · exact ⟨zero,zero,init,Or.inr h⟩

theorem T302 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((b ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · refine ⟨succ (succ b),succ b,init,Or.inl ?_⟩
    have z := chain h _ zx
    have n1 := next_in h
    have n2 := next_in n1
    have xb := reaches_seed h
    have yb := step b
    have yc := step (succ b)
    have zc : zero ∈ᵥ succ b := ins.mpr (.inr z)
    have db : b ∈ᵥ succ (succ b) := ins.mpr (.inr yb)
    have dc : x ∈ᵥ succ (succ b) := ins.mpr (.inr xb)
    grind
  · exact ⟨zero,zero,init,Or.inr h⟩

theorem T303 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ b ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · refine ⟨succ (succ b),succ b,init,Or.inl ?_⟩
    have z := chain h _ zx
    have n1 := next_in h
    have n2 := next_in n1
    have xb := reaches_seed h
    have yb := step b
    have yc := step (succ b)
    have zc : zero ∈ᵥ succ b := ins.mpr (.inr z)
    have db : b ∈ᵥ succ (succ b) := ins.mpr (.inr yb)
    have dc : x ∈ᵥ succ (succ b) := ins.mpr (.inr xb)
    grind
  · exact ⟨zero,zero,init,Or.inr h⟩

theorem T304 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ a ∧ c ∈ᵥ d ∧ d ∈ᵥ a) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · refine ⟨succ b,succ (succ b),init,Or.inl ?_⟩
    have z := chain h _ zx
    have n1 := next_in h
    have n2 := next_in n1
    have xb := reaches_seed h
    have yb := step b
    have yc := step (succ b)
    have zc : zero ∈ᵥ succ b := ins.mpr (.inr z)
    have db : b ∈ᵥ succ (succ b) := ins.mpr (.inr yb)
    have dc : x ∈ᵥ succ (succ b) := ins.mpr (.inr xb)
    grind
  · exact ⟨zero,zero,init,Or.inr h⟩

theorem T305 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ a ∧ d ∈ᵥ b ∧ d ∈ᵥ x) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · refine ⟨succ b,zero,init,Or.inl ?_⟩
    have z := chain h _ zx
    have n1 := next_in h
    have n2 := next_in n1
    have xb := reaches_seed h
    have yb := step b
    have yc := step (succ b)
    have zc : zero ∈ᵥ succ b := ins.mpr (.inr z)
    have db : b ∈ᵥ succ (succ b) := ins.mpr (.inr yb)
    have dc : x ∈ᵥ succ (succ b) := ins.mpr (.inr xb)
    grind
  · exact ⟨zero,zero,init,Or.inr h⟩

theorem T306 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ a ∧ d ∈ᵥ b ∧ d ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,?_⟩
  intro b
  by_cases h : b ∈ᵥ a
  · refine ⟨succ b,zero,init,Or.inl ?_⟩
    have z := chain h _ zx
    have n1 := next_in h
    have n2 := next_in n1
    have xb := reaches_seed h
    have yb := step b
    have yc := step (succ b)
    have zc : zero ∈ᵥ succ b := ins.mpr (.inr z)
    have db : b ∈ᵥ succ (succ b) := ins.mpr (.inr yb)
    have dc : x ∈ᵥ succ (succ b) := ins.mpr (.inr xb)
    grind
  · exact ⟨zero,zero,init,Or.inr h⟩

theorem T307 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ d) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,zero,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have zz := chain h _ zx
    have n1 := next_in h
    have n2 := step c
    have n3 : zero ∈ᵥ succ c := ins.mpr (.inr zz)
    have xc := reaches_seed h
    exact ⟨succ c,by grind⟩
  · exact ⟨zero,by grind⟩

theorem T308 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ b ∈ᵥ x ∧ c ∈ᵥ d ∧ d ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,zero,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have zz := chain h _ zx
    have n1 := next_in h
    have n2 := step c
    have n3 : zero ∈ᵥ succ c := ins.mpr (.inr zz)
    have xc := reaches_seed h
    exact ⟨succ c,by grind⟩
  · exact ⟨zero,by grind⟩

theorem T309 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ b ∈ᵥ d ∧ c ∈ᵥ d ∧ d ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,zero,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have zz := chain h _ zx
    have n1 := next_in h
    have n2 := step c
    have n3 : zero ∈ᵥ succ c := ins.mpr (.inr zz)
    have xc := reaches_seed h
    exact ⟨succ c,by grind⟩
  · exact ⟨zero,by grind⟩

theorem T310 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (x ∈ᵥ b ∧ ((b ∈ᵥ a ∧ c ∈ᵥ d ∧ d ∈ᵥ a ∧ d ∈ᵥ b) ∨ ¬(c ∈ᵥ b)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨succ a,a,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have ht := step c
    have q := step a
    have h1 := next_in h
    have h2 : succ c ∈ᵥ succ a := ins.mpr (.inr h1)
    exact ⟨succ c,by grind⟩
  · have q := step a
    exact ⟨zero,by grind⟩

theorem T311 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (b ∈ᵥ a ∧ ((c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ b ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit (succ x) succ
  have init := start_in (succ x) succ
  have xs := step x
  refine ⟨a,succ x,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have h1 := chain h x xs
    have h2 := step c
    have h3 := next_in h
    have h4 := reaches_seed h
    have h5 : x ∈ᵥ succ c := ins.mpr (.inr h1)
    exact ⟨succ c,by grind⟩
  · exact ⟨zero,by grind⟩

theorem T312 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (b ∈ᵥ a ∧ ((c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ c ∧ x ∈ᵥ d) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit (succ x) succ
  have init := start_in (succ x) succ
  have xs := step x
  refine ⟨a,succ x,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have h1 := chain h x xs
    have h2 := step c
    have h3 := next_in h
    have h4 := reaches_seed h
    have h5 : x ∈ᵥ succ c := ins.mpr (.inr h1)
    exact ⟨succ c,by grind⟩
  · exact ⟨zero,by grind⟩

theorem T313 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (b ∈ᵥ a ∧ ((b ∈ᵥ d ∧ c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit (succ x) succ
  have init := start_in (succ x) succ
  have xs := step x
  refine ⟨a,succ x,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have h1 := chain h x xs
    have h2 := step c
    have h3 := next_in h
    have h4 := reaches_seed h
    have h5 : x ∈ᵥ succ c := ins.mpr (.inr h1)
    exact ⟨succ c,by grind⟩
  · exact ⟨zero,by grind⟩

theorem T314 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (a ∈ᵥ b ∧ x ∈ᵥ a ∧ ((c ∈ᵥ d ∧ d ∈ᵥ a ∧ d ∈ᵥ b) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,succ a,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have ht := step c
    have q := step a
    have h1 := next_in h
    have h2 : succ c ∈ᵥ succ a := ins.mpr (.inr h1)
    exact ⟨succ c,by grind⟩
  · have q := step a
    exact ⟨zero,by grind⟩

theorem T315 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (b ∈ᵥ x ∧ x ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit x succ
  have init := start_in x succ
  have zx : zero ∈ᵥ x := mem0 (n+2)
  refine ⟨a,zero,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have zz := chain h _ zx
    have n1 := next_in h
    have n2 := step c
    have n3 : zero ∈ᵥ succ c := ins.mpr (.inr zz)
    have xc := reaches_seed h
    exact ⟨succ c,by grind⟩
  · exact ⟨zero,by grind⟩

theorem T316 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (b ∈ᵥ a ∧ x ∈ᵥ b ∧ ((c ∈ᵥ d ∧ d ∈ᵥ a ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let a := orbit (succ x) succ
  have init := start_in (succ x) succ
  have xs := step x
  refine ⟨a,succ x,?_⟩
  intro c
  by_cases h : c ∈ᵥ a
  · have h1 := chain h x xs
    have h2 := step c
    have h3 := next_in h
    have h4 := reaches_seed h
    have h5 : x ∈ᵥ succ c := ins.mpr (.inr h1)
    exact ⟨succ c,by grind⟩
  · exact ⟨zero,by grind⟩

end Rayo55.Boundary
