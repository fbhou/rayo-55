import Std

/- Lean 4, standard library only.  This file checks the upper bound's
   mathematical meaning and the terminal list in MANUAL.md.  It does not
   formalize the large enumeration or the soundness of the C++ programs.
   All structural hypotheses are explicit parameters, not new axioms. -/
namespace Rayo55

universe u

class Frame (S : Type u) where
  mem : S → S → Prop
  zero : S
  add : S → S → S
  range : (Nat → S) → S
  empty (t : S) : ¬ mem t zero
  insert_iff (t a b : S) : mem t (add a b) ↔ t = a ∨ mem t b
  range_iff (t : S) (f : Nat → S) : mem t (range f) ↔ ∃ i, t = f i
  ext (a b : S) : (∀ t, mem t a ↔ mem t b) → a = b
  founded : WellFounded mem

open Frame
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

def sing (t : S) := add t zero
def pair (a b : S) := add a (sing b)
def triple (a b c : S) := add a (pair b c)
def succ (t : S) := add t t
def num : Nat → S
  | 0 => zero
  | k+1 => succ (num k)

theorem smem {t a : S} : t ∈ᵥ sing a ↔ t = a := by
  simp [sing, insert_iff, empty]

theorem pmem {t a b : S} : t ∈ᵥ pair a b ↔ t = a ∨ t = b := by
  simp [pair, insert_iff, smem]

theorem tm {t a b c : S} : t ∈ᵥ triple a b c ↔ t = a ∨ t = b ∨ t = c := by
  simp [triple, insert_iff, pmem]

theorem ins {t a : S} : t ∈ᵥ succ a ↔ t = a ∨ t ∈ᵥ a := insert_iff _ _ _
theorem step (a : S) : a ∈ᵥ succ a := ins.mpr (.inl rfl)
theorem self_s (a : S) : a ∈ᵥ sing a := smem.mpr rfl
theorem fst_p (a b : S) : a ∈ᵥ pair a b := pmem.mpr (.inl rfl)
theorem snd_p (a b : S) : b ∈ᵥ pair a b := pmem.mpr (.inr rfl)

theorem minimal (p : S → Prop) (t : S) (ht : p t) :
    ∃ y, p y ∧ ∀ z, Relation.TransGen mem z y → ¬p z := by
  classical
  induction t using (Frame.founded (S := S)).transGen.induction with
  | h t ih =>
    by_cases H : ∃ z, Relation.TransGen mem z t ∧ p z
    · obtain ⟨z, hz, hzp⟩ := H
      exact ih z hz hzp
    · exact ⟨t, ht, fun z hz hzp => H ⟨z,hz,hzp⟩⟩

theorem ir (a : S) : ¬a ∈ᵥ a := by
  obtain ⟨y, rfl, H⟩ := minimal (fun t => t = a) a rfl
  exact fun ha => H y (.single ha) rfl

theorem cycle {a b : S} (ab : a ∈ᵥ b) (ba : b ∈ᵥ a) : False := by
  obtain ⟨y, rfl, H⟩ := minimal (fun t => t = a) a rfl
  exact H y (.tail (.single ab) ba) rfl

theorem transitive (n : Nat) {a b : S} (ab : a ∈ᵥ b) (bn : b ∈ᵥ (num n : S)) :
    a ∈ᵥ (num n : S) := by
  induction n generalizing a b with
  | zero => exact (empty b bn).elim
  | succ n ih =>
    apply ins.mpr
    right
    rcases ins.mp bn with rfl|h
    · exact ab
    · exact ih ab h

theorem mem0 (n : Nat) : (zero : S) ∈ᵥ num (n+1) := by
  induction n with
  | zero => exact step zero
  | succ n ih => exact ins.mpr (.inr ih)

theorem mem1 (n : Nat) : (sing zero : S) ∈ᵥ num (n+2) := by
  induction n with
  | zero => exact step (sing zero)
  | succ n ih => exact ins.mpr (.inr ih)

theorem nz (n : Nat) : (num (n+2) : S) ≠ zero := by
  intro h
  exact empty zero (h ▸ mem0 (S := S) (n+1))

theorem not_single (n : Nat) (y : S) : num (n+2) ≠ sing y := by
  intro h
  have h0 : (zero : S) = y := smem.mp (h ▸ mem0 (S := S) (n+1))
  have h1 : sing (zero : S) = y := smem.mp (h ▸ mem1 (S := S) n)
  have bad := h1.trans h0.symm
  exact empty zero (bad ▸ self_s (zero : S))

def orbitSeq (start : S) (f : S → S) : Nat → S
  | 0 => start
  | n+1 => f (orbitSeq start f n)

def orbit (start : S) (f : S → S) := range (orbitSeq start f)
theorem start_in (a : S) (f : S → S) : a ∈ᵥ orbit a f :=
  (range_iff _ _).mpr ⟨0,rfl⟩

theorem next_in {a c : S} {f : S → S} (h : c ∈ᵥ orbit a f) :
    f c ∈ᵥ orbit a f := by
  obtain ⟨i,rfl⟩ := (range_iff _ _).mp h
  exact (range_iff _ _).mpr ⟨i+1,rfl⟩

theorem in_orbit {a c : S} {f : S → S} (h : c ∈ᵥ orbit a f) :
    c = a ∨ ∃ b, c = f b := by
  obtain ⟨i,rfl⟩ := (range_iff _ _).mp h
  cases i with
  | zero => exact Or.inl rfl
  | succ i => exact Or.inr ⟨_,rfl⟩

def UniqueAt (P : S → Prop) (x : S) := P x ∧ ∀ y, P y → y = x
def Avoids (P : S → Prop) := ∀ n : Nat, ¬UniqueAt P (num (n+2))

theorem always {P : S → Prop} (h : ∀ n, P (num (n+2))) : Avoids P := by
  intro n u
  have hx : (num (n+2) : S) ∈ᵥ num (n+1+2) := step _
  rw [u.2 _ (h (n+1))] at hx
  exact ir _ hx

theorem never {P : S → Prop} (h : ∀ n, ¬P (num (n+2))) : Avoids P :=
  fun n u => h n u.1

-- The primitive parse of upper55.txt. Repeated binders use distinct names.
def upper (x : S) : Prop :=
  ¬∃ a, ¬((∃ b, b ∈ᵥ x ∧ ¬a = b) ∧ ¬((∃ c, c ∈ᵥ a) ∧ (∃ d, d ∈ᵥ x ∧ a ∈ᵥ d)))

theorem upper_characterization (x : S) : upper x ↔ x = num 2 := by
  classical
  unfold upper
  rw [not_exists]
  constructor
  · intro h
    have h' := fun a => Classical.not_not.mp (h a)
    have small : ∀ d, d ∈ᵥ x → d = zero ∨ d = sing zero := by
      intro d hd
      have all0 : ∀ a, a ∈ᵥ d → a = zero := by
        intro a ha
        apply Frame.ext
        intro c
        exact ⟨fun hc => ((h' a).2 ⟨⟨c,hc⟩,⟨d,hd,ha⟩⟩).elim,
               fun hc => (empty c hc).elim⟩
      by_cases hn : ∃ a, a ∈ᵥ d
      · obtain ⟨a,ha⟩ := hn
        right
        apply Frame.ext
        intro t
        rw [smem]
        exact ⟨all0 t, fun e => (e.trans (all0 a ha).symm).symm ▸ ha⟩
      · left
        exact Frame.ext _ _ (fun t => ⟨fun ht => (hn ⟨t,ht⟩).elim,fun ht => (empty t ht).elim⟩)
    have both : ∀ a b : S, (∀ d, d ∈ᵥ x → d = a ∨ d = b) → b ∈ᵥ x := by
      intro a b hh
      obtain ⟨w,hw,ne⟩ := (h' a).1
      rcases hh w hw with eq|eq
      · exact (ne eq.symm).elim
      · exact eq ▸ hw
    apply Frame.ext
    intro d
    change d ∈ᵥ x ↔ d ∈ᵥ pair (sing zero) zero
    rw [pmem]
    constructor
    · exact fun hd => (small d hd).symm
    · rintro (rfl|rfl)
      · exact both _ _ small
      · exact both _ _ (fun t ht => (small t ht).symm)
  · rintro rfl a
    apply Classical.not_not.mpr
    constructor
    · by_cases e : a = zero
      · exact ⟨sing zero, mem1 0, fun bad => empty zero ((bad.symm.trans e) ▸ self_s (zero : S))⟩
      · exact ⟨zero, mem0 1, e⟩
    · rintro ⟨⟨c,hc⟩,d,hd,ha⟩
      rcases (pmem (a := sing (zero : S)) (b := zero)).mp hd with rfl|rfl
      · rw [smem.mp ha] at hc
        exact empty c hc
      · exact empty a ha

theorem upper_unique : UniqueAt (upper (S := S)) (num 2) :=
  ⟨(upper_characterization _).mpr rfl,fun _ => (upper_characterization _).mp⟩

theorem literal_upper : UniqueAt (fun x : S => (¬(∃ a, (¬((∃ b, (b ∈ᵥ x ∧ (¬a = b))) ∧ (¬((∃ b, b ∈ᵥ a) ∧ (∃ b, (b ∈ᵥ x ∧ a ∈ᵥ b))))))))) (num 2) := upper_unique

omit [Frame S] in
theorem guarded {P Q : S → Prop} :
    (¬∃ t, P t ∧ ¬Q t) ↔ ∀ t, P t → Q t := by
  constructor
  · intro h t pt
    exact Classical.byContradiction (fun nq => h ⟨t,pt,nq⟩)
  · rintro h ⟨t,pt,nq⟩
    exact nq (h t pt)

omit [Frame S] in
theorem unrestricted {P : S → Prop} :
    (¬∃ t, ¬P t) ↔ ∀ t, P t := by
  simp only [not_exists,Classical.not_not]

omit [Frame S] in
theorem alternatives {P Q : S → Prop} (h : ¬∃ t, ¬P t ∧ ¬Q t) (t : S) :
    P t ∨ Q t := by
  by_cases pt : P t
  · exact .inl pt
  · exact .inr (guarded.mp h t pt)

theorem avoid_orbit (n : Nat) {a : S} (h : a ∈ᵥ orbit zero sing) :
    a ≠ num (n+2) ∧ ¬ ((num (n+2) : S) ∈ᵥ a) := by
  have hn : ∀ a : S, a ∈ᵥ orbit zero sing → a ≠ num (n+2) := by
    intro b hb
    rcases in_orbit hb with rfl | ⟨y,rfl⟩
    · exact (nz n).symm
    · exact (not_single n y).symm
  refine ⟨hn a h, ?_⟩
  obtain ⟨i,rfl⟩ := (range_iff _ _).mp h
  cases i with
  | zero => exact empty _
  | succ i =>
    intro hi
    exact hn (orbitSeq zero sing i) ((range_iff _ _).mpr ⟨i,rfl⟩) (smem.mp hi).symm

omit [Frame S] in
theorem avoid_one {a b : S} (ne : a ≠ b) (t : S) :
    ∃ v, (v = a ∨ v = b) ∧ t ≠ v := by
  by_cases h : t = a
  · exact ⟨b, Or.inr rfl, h.symm ▸ ne⟩
  · exact ⟨a, Or.inl rfl, h⟩

theorem two_links (n : Nat) :
    ∃ u v : S, u ≠ v ∧ num (n+2) ∈ᵥ u ∧ num (n+2) ∈ᵥ v := by
  let x := (num (n+2) : S)
  refine ⟨sing x,pair x zero,?_,self_s _,fst_p _ _⟩
  intro eq
  have h : zero ∈ᵥ sing x := eq.symm ▸ snd_p x zero
  exact nz n (smem.mp h).symm

theorem apart (t : S) : t ≠ sing t := by
  intro e
  have h := self_s t
  rw [← e] at h
  exact ir t h

-- A pair of total correspondences used for the 108 transport cases.
def Grows (s a b : S) :=
  (s = a ↔ succ s = b) ∧ (∀ v, v ∈ᵥ a → v ∈ᵥ b)

def Leaf (s a b : S) := (a ∈ᵥ s ↔ b ∈ᵥ succ s)

theorem growForward (s a : S) : ∃ b, Grows s a b := by
  by_cases h : s = a
  · subst a
    exact ⟨succ s,iff_of_true rfl rfl,fun v hv => ins.mpr (.inr hv)⟩
  by_cases k : succ s = a
  · have ne : succ s ≠ succ a := by
      rw [k]
      intro e
      have ha := step a
      rw [← e] at ha
      exact ir a ha
    exact ⟨succ a,iff_of_false h ne,fun v hv => ins.mpr (.inr hv)⟩
  · exact ⟨a,iff_of_false h k,fun _ hv => hv⟩

theorem growBackward (n : Nat) (b : S) : ∃ a, Grows (num (n+1)) a b := by
  let s : S := num (n+1)
  by_cases h : succ s = b
  · subst b
    exact ⟨s,iff_of_true rfl rfl,fun _ hv => ins.mpr (.inr hv)⟩
  have ne : s ≠ zero := by
    intro he
    have hz : zero ∈ᵥ s := mem0 n
    rw [he] at hz
    exact empty _ hz
  exact ⟨zero,iff_of_false ne h,fun v hv => (empty v hv).elim⟩

theorem leafForward (s a : S) : ∃ b, Leaf s a b := by
  by_cases h : a ∈ᵥ s
  · exact ⟨s,iff_of_true h (step _)⟩
  · exact ⟨succ s,iff_of_false h (ir _)⟩

theorem leafBackward (n : Nat) (b : S) : ∃ a, Leaf (num (n+1)) a b := by
  by_cases h : b ∈ᵥ (num (n+2) : S)
  · exact ⟨zero,iff_of_true (mem0 n) h⟩
  · exact ⟨num (n+1),iff_of_false (ir _) h⟩

theorem upward {P : S → Prop} (h : ∀ n, P (num (n+2)) → P (num (n+3))) :
    Avoids P := by
  intro n u
  have ht : (num (n+2) : S) ∈ᵥ num (n+3) := step _
  rw [u.2 _ (h n u.1)] at ht
  exact ir _ ht

theorem downward {P : S → Prop} (h : ∀ n, P (num (n+2)) → P (num (n+1))) :
    Avoids P := by
  intro n u
  have ht : (num (n+1) : S) ∈ᵥ num (n+2) := step _
  rw [u.2 _ (h n u.1)] at ht
  exact ir _ ht

theorem onAnd {p q r t : Prop} (h : p → r) (k : q → t) : p ∧ q → r ∧ t :=
  fun a => ⟨h a.1, k a.2⟩

theorem onNot {p q : Prop} (h : q → p) : ¬p → ¬q :=
  fun f g => f (h g)

omit [Frame S] in
theorem onSome {p q : S → Prop} (h : ∀ a, p a → q a) : (∃ a, p a) → ∃ a, q a :=
  fun ⟨a,ha⟩ => ⟨a,h a ha⟩

omit [Frame S] in
theorem matchSome {p q : S → Prop} {r : S → S → Prop}
    (total : ∀ a, ∃ b, r a b) (h : ∀ a b, r a b → p a → q b) :
    (∃ a, p a) → ∃ b, q b := by
  rintro ⟨a,ha⟩
  obtain ⟨b,hb⟩ := total a
  exact ⟨b,h a b hb ha⟩

-- Terminal formulas.

theorem L0 : Avoids (fun x : S => ∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c d, b ∈ᵥ c ∧ c ∈ᵥ a ∧ d ∈ᵥ b))) := by
  apply always
  intro n
  let x : S := num (n+2)
  refine ⟨orbit x sing, start_in _ _, guarded.mpr ?_⟩
  intro b hb
  have h : ∃ d, d ∈ᵥ b := by
    rcases in_orbit hb with rfl | ⟨t,rfl⟩
    · exact ⟨zero,mem0 (n+1)⟩
    · exact ⟨t,self_s _⟩
  obtain ⟨d,hd⟩ := h
  exact ⟨sing b,d,self_s _,next_in hb,hd⟩

theorem L1 : Avoids (fun x : S => ∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c d, b ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply always
  intro n
  let x : S := num (n+2)
  refine ⟨orbit x sing, start_in _ _, guarded.mpr ?_⟩
  intro b hb
  exact ⟨sing b,sing (sing b),self_s _,self_s _,next_in (next_in hb)⟩

theorem L2 : Avoids (fun x : S => ∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c d, b ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply always
  intro n
  let x : S := num (n+2)
  refine ⟨orbit x sing, start_in _ _, guarded.mpr ?_⟩
  intro b hb
  exact ⟨sing (sing b),sing b,self_s _,next_in (next_in hb),self_s _⟩

theorem L3 : Avoids (fun x : S => ∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c d, c ∈ᵥ b ∧ d ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,ha,h⟩
  obtain ⟨b,hb,low⟩ := minimal (fun t => t ∈ᵥ a) x ha
  obtain ⟨c,d,hc,hd,dc⟩ := guarded.mp h b hb
  exact low d (.tail (.single dc) hc) hd

theorem L4 : Avoids (fun x : S => ∃ a b, x ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, b ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply always
  intro n
  let x : S := num (n+2)
  refine ⟨orbit x (pair zero),zero,start_in _ _,guarded.mpr ?_⟩
  intro c hc
  have h : zero ∈ᵥ c := by
    rcases in_orbit hc with rfl|⟨u,rfl⟩
    · exact mem0 (n+1)
    · exact fst_p _ _
  exact ⟨pair zero c,h,snd_p _ _,next_in hc⟩

theorem L5 : Avoids (fun x : S => ∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, x ∈ᵥ d ∧ a = c ∧ d ∈ᵥ b))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,p,q,hd⟩ := guarded.mp h x ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem L6 : Avoids (fun x : S => ∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, a ∈ᵥ c ∧ d ∈ᵥ a ∧ d ∈ᵥ b))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,p,q,hd⟩ := guarded.mp h x ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have cyc := @cycle S _
  grind

theorem L7 : Avoids (fun x : S => ∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, a = c ∧ a ∈ᵥ d ∧ d ∈ᵥ b))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,q,p,hd⟩ := guarded.mp h x ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem L8 : Avoids (fun x : S => ∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, a = c ∧ c ∈ᵥ d ∧ d ∈ᵥ b))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,q,p,hd⟩ := guarded.mp h x ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem L9 : Avoids (fun x : S => ∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, a ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ b))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,p,q,hd⟩ := guarded.mp h x ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have cyc := @cycle S _
  grind

theorem L10 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x ∈ᵥ c ∧ b ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let u := sing x
  let v := pair x u
  let W := pair u v
  have uv : u ∈ᵥ v := snd_p x u
  have hu : u ∈ᵥ W := fst_p u v
  have hv : v ∈ᵥ W := snd_p u v
  have allx : ∀ t, t ∈ᵥ W → x ∈ᵥ t := by
    intro t ht
    rcases pmem.mp ht with rfl | rfl
    · exact self_s _
    · exact fst_p _ _
  exact ⟨W,u,hu,guarded.mpr fun t ht => ⟨v,allx t ht,uv,hv⟩⟩

theorem L11 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply always
  intro n
  let x : S := num (n+2)
  refine ⟨orbit (sing x) (pair x),sing x,start_in _ _,guarded.mpr ?_⟩
  intro c hc
  have h : x ∈ᵥ c := by
    rcases in_orbit hc with rfl | ⟨t,rfl⟩
    · exact self_s _
    · exact fst_p _ _
  exact ⟨pair x c,h,snd_p _ _,next_in hc⟩

theorem L12 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x ∈ᵥ c ∧ d ∈ᵥ x ∧ d ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,p,q,hd⟩ := guarded.mp h b ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have cyc := @cycle S _
  grind

theorem L13 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x ∈ᵥ c ∧ d ∈ᵥ a ∧ d ∈ᵥ b))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let u := sing x
  let v := pair x u
  let W := pair u v
  have uv : u ∈ᵥ v := snd_p x u
  have hu : u ∈ᵥ W := fst_p u v
  have hv : v ∈ᵥ W := snd_p u v
  have allx : ∀ t, t ∈ᵥ W → x ∈ᵥ t := by
    intro t ht
    rcases pmem.mp ht with rfl | rfl
    · exact self_s _
    · exact fst_p _ _
  exact ⟨W,v,hv,guarded.mpr fun t ht => ⟨u,allx t ht,hu,uv⟩⟩

theorem L14 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x = c ∧ x ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,q,p,hd⟩ := guarded.mp h b ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem L15 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x = c ∧ b ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,q,p,hd⟩ := guarded.mp h b ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem L16 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x = c ∧ c ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,q,p,hd⟩ := guarded.mp h b ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem L17 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x ∈ᵥ d ∧ c ∈ᵥ x ∧ d ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,p,q,hd⟩ := guarded.mp h b ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have cyc := @cycle S _
  grind

theorem L18 : Avoids (fun x : S => ∃ a b c, b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(x ∈ᵥ d ∧ c ∈ᵥ a ∧ c ∈ᵥ b))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let u := sing x
  let v := pair x u
  let W := pair u v
  have uv : u ∈ᵥ v := snd_p x u
  have hu : u ∈ᵥ W := fst_p u v
  have hv : v ∈ᵥ W := snd_p u v
  have allx : ∀ t, t ∈ᵥ W → x ∈ᵥ t := by
    intro t ht
    rcases pmem.mp ht with rfl | rfl
    · exact self_s _
    · exact fst_p _ _
  exact ⟨W,v,u,hv,guarded.mpr fun t ht => ⟨allx t ht,hu,uv⟩⟩

theorem L19 : Avoids (fun x : S => ∃ a b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(x ∈ᵥ d ∧ a ∈ᵥ b ∧ c ∈ᵥ a))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let u := sing x
  let v := pair x u
  let W := pair u v
  have uv : u ∈ᵥ v := snd_p x u
  have hu : u ∈ᵥ W := fst_p u v
  have hv : v ∈ᵥ W := snd_p u v
  have allx : ∀ t, t ∈ᵥ W → x ∈ᵥ t := by
    intro t ht
    rcases pmem.mp ht with rfl | rfl
    · exact self_s _
    · exact fst_p _ _
  exact ⟨v,W,u,hu,guarded.mpr fun t ht => ⟨allx t ht,hv,uv⟩⟩

theorem L20 : Avoids (fun x : S => ∃ a b c, a ∈ᵥ c ∧ b ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(x ∈ᵥ d ∧ b ∈ᵥ a))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let u := sing x
  let v := pair x u
  let W := pair u v
  have uv : u ∈ᵥ v := snd_p x u
  have hu : u ∈ᵥ W := fst_p u v
  have hv : v ∈ᵥ W := snd_p u v
  have allx : ∀ t, t ∈ᵥ W → x ∈ᵥ t := by
    intro t ht
    rcases pmem.mp ht with rfl | rfl
    · exact self_s _
    · exact fst_p _ _
  exact ⟨v,u,W,hv,hu,guarded.mpr fun t ht => ⟨allx t ht,uv⟩⟩

theorem L21 : Avoids (fun x : S => ∃ a b c, b ∈ᵥ c ∧ c ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(x ∈ᵥ d ∧ b ∈ᵥ a))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let u := sing x
  let v := pair x u
  let W := pair u v
  have uv : u ∈ᵥ v := snd_p x u
  have hu : u ∈ᵥ W := fst_p u v
  have hv : v ∈ᵥ W := snd_p u v
  have allx : ∀ t, t ∈ᵥ W → x ∈ᵥ t := by
    intro t ht
    rcases pmem.mp ht with rfl | rfl
    · exact self_s _
    · exact fst_p _ _
  exact ⟨W,u,v,uv,hv,guarded.mpr fun t ht => ⟨allx t ht,hu⟩⟩

theorem L22 : Avoids (fun x : S => ∃ a b c, c ∈ᵥ a ∧ c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ a ∧ ¬(x ∈ᵥ d ∧ b ∈ᵥ a))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let u := sing x
  let v := pair x u
  let W := pair u v
  have uv : u ∈ᵥ v := snd_p x u
  have hu : u ∈ᵥ W := fst_p u v
  have hv : v ∈ᵥ W := snd_p u v
  have allx : ∀ t, t ∈ᵥ W → x ∈ᵥ t := by
    intro t ht
    rcases pmem.mp ht with rfl | rfl
    · exact self_s _
    · exact fst_p _ _
  exact ⟨W,v,u,hu,uv,guarded.mpr fun t ht => ⟨allx t ht,hv⟩⟩

theorem L23 : Avoids (fun x : S => ∃ a, a ∈ᵥ x ∧ ¬(∃ b c, b ∈ᵥ c ∧ c ∈ᵥ x ∧ ¬(∃ d, b ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,ha,h⟩
  apply h
  refine ⟨num n,num (n+1),step _,step _,?_⟩
  rintro ⟨d,nd,da⟩
  have dtop : d ∈ᵥ num (n+1) := by
    rcases ins.mp ha with rfl | h'
    · exact da
    · exact transitive (n+1) da h'
  rcases ins.mp dtop with rfl | dn
  · exact ir _ nd
  · exact cycle dn nd

theorem B0 : Avoids (fun x : S => ¬(∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c d, b ∈ᵥ c ∧ c ∈ᵥ a ∧ d ∈ᵥ b)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  refine ⟨orbit x sing, start_in _ _, guarded.mpr ?_⟩
  intro b hb
  have h : ∃ d, d ∈ᵥ b := by
    rcases in_orbit hb with rfl | ⟨t,rfl⟩
    · exact ⟨zero,mem0 (n+1)⟩
    · exact ⟨t,self_s _⟩
  obtain ⟨d,hd⟩ := h
  exact ⟨sing b,d,self_s _,next_in hb,hd⟩

theorem B1 : Avoids (fun x : S => ¬(∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c d, b ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  refine ⟨orbit x sing, start_in _ _, guarded.mpr ?_⟩
  intro b hb
  exact ⟨sing b,sing (sing b),self_s _,self_s _,next_in (next_in hb)⟩

theorem B2 : Avoids (fun x : S => ¬(∃ a, x ∈ᵥ a ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c d, b ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ c)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  refine ⟨orbit x sing, start_in _ _, guarded.mpr ?_⟩
  intro b hb
  exact ⟨sing (sing b),sing b,self_s _,next_in (next_in hb),self_s _⟩

theorem B3 : Avoids (fun x : S => ¬(∃ a b, x ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, b ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  refine ⟨orbit x (pair zero),zero,start_in _ _,guarded.mpr ?_⟩
  intro c hc
  have h : zero ∈ᵥ c := by
    rcases in_orbit hc with rfl|⟨u,rfl⟩
    · exact mem0 (n+1)
    · exact fst_p _ _
  exact ⟨pair zero c,h,snd_p _ _,next_in hc⟩

theorem B4 : Avoids (fun x : S => ¬(∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, x ∈ᵥ a ∧ b ∈ᵥ a ∧ d ∈ᵥ c)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let b := sing x
  let a := triple zero x b
  refine ⟨a,b,self_s _,guarded.mpr ?_⟩
  intro c hc
  have e : c = x := smem.mp hc
  rw [e]
  refine ⟨zero,?_,?_,mem0 (n+1)⟩ <;> simp [a,tm,x]

theorem B5 : Avoids (fun x : S => ¬(∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, x ∈ᵥ d ∧ a = c ∧ d ∈ᵥ b)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,p,q,hd⟩ := guarded.mp h x ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem B6 : Avoids (fun x : S => ¬(∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, a = c ∧ a ∈ᵥ d ∧ d ∈ᵥ b)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,q,p,hd⟩ := guarded.mp h x ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem B7 : Avoids (fun x : S => ¬(∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, a = c ∧ c ∈ᵥ d ∧ d ∈ᵥ b)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,q,p,hd⟩ := guarded.mp h x ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem B8 : Avoids (fun x : S => ¬(∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, a ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ b)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,p,q,hd⟩ := guarded.mp h x ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have cyc := @cycle S _
  grind

theorem B9 : Avoids (fun x : S => ¬(∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, b ∈ᵥ a ∧ c ∈ᵥ a ∧ d ∈ᵥ c)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let b := sing x
  let a := triple zero x b
  refine ⟨a,b,self_s _,guarded.mpr ?_⟩
  intro c hc
  have e : c = x := smem.mp hc
  rw [e]
  refine ⟨zero,?_,?_,mem0 (n+1)⟩ <;> simp [a,tm,x]

theorem B10 : Avoids (fun x : S => ¬(∃ a b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ a ∧ d ∈ᵥ c)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let b := sing x
  let a := triple zero x b
  refine ⟨a,b,self_s _,guarded.mpr ?_⟩
  intro c hc
  have e : c = x := smem.mp hc
  rw [e]
  refine ⟨zero,?_,?_,mem0 (n+1)⟩ <;> simp [a,tm,x]

theorem B11 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  refine ⟨orbit (sing x) (pair x),sing x,start_in _ _,guarded.mpr ?_⟩
  intro c hc
  have h : x ∈ᵥ c := by
    rcases in_orbit hc with rfl | ⟨t,rfl⟩
    · exact self_s _
    · exact fst_p _ _
  exact ⟨pair x c,h,snd_p _ _,next_in hc⟩

theorem B12 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x ∈ᵥ c ∧ d ∈ᵥ x ∧ d ∈ᵥ a)))) := by
  apply always
  intro n
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,p,q,hd⟩ := guarded.mp h b ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have cyc := @cycle S _
  grind

theorem B13 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x = c ∧ x ∈ᵥ d ∧ d ∈ᵥ a)))) := by
  apply always
  intro n
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,q,p,hd⟩ := guarded.mp h b ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem B14 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x = c ∧ b ∈ᵥ d ∧ d ∈ᵥ a)))) := by
  apply always
  intro n
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,q,p,hd⟩ := guarded.mp h b ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem B15 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x = c ∧ c ∈ᵥ d ∧ d ∈ᵥ a)))) := by
  apply always
  intro n
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,q,p,hd⟩ := guarded.mp h b ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have hself := @ir S _
  grind

theorem B16 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, x ∈ᵥ d ∧ c ∈ᵥ x ∧ d ∈ᵥ a)))) := by
  apply always
  intro n
  rintro ⟨a,b,ht,h⟩
  obtain ⟨d,p,q,hd⟩ := guarded.mp h b ht
  obtain ⟨e,s,t,he⟩ := guarded.mp h d hd
  have cyc := @cycle S _
  grind

theorem B17 : Avoids (fun x : S => ¬(∃ a b c, x ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(x ∈ᵥ a ∧ b ∈ᵥ a ∧ c ∈ᵥ d)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let b := sing x
  let a := triple zero x b
  refine ⟨a,b,zero,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = x := smem.mp hd
  rw [e]
  refine ⟨?_,?_,mem0 (n+1)⟩ <;> simp [a,tm,x]

theorem B18 : Avoids (fun x : S => ¬(∃ a b c, x ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ d ∧ d ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let b := sing x
  let a := triple zero x b
  refine ⟨a,b,zero,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = x := smem.mp hd
  rw [e]
  refine ⟨?_,mem0 (n+1),?_⟩ <;> simp [a,tm,x]

theorem B19 : Avoids (fun x : S => ¬(∃ a b c, x ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(x ∈ᵥ b ∧ a = d ∧ c ∈ᵥ b)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let c := sing x
  refine ⟨x,pair x c,c,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = x := smem.mp hd
  rw [e]
  simp [pmem,x]

theorem B20 : Avoids (fun x : S => ¬(∃ a b c, x ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(a ∈ᵥ b ∧ a = d ∧ c ∈ᵥ b)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let c := sing x
  refine ⟨x,pair x c,c,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = x := smem.mp hd
  rw [e]
  simp [pmem,x]

theorem B21 : Avoids (fun x : S => ¬(∃ a b c, x ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(a = d ∧ c ∈ᵥ b ∧ d ∈ᵥ b)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let c := sing x
  refine ⟨x,pair x c,c,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = x := smem.mp hd
  rw [e]
  simp [pmem,x]

theorem B22 : Avoids (fun x : S => ¬(∃ a b c, x ∈ᵥ c ∧ ¬(∃ d, d ∈ᵥ c ∧ ¬(b ∈ᵥ a ∧ b ∈ᵥ d ∧ c ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let b := sing x
  let a := triple zero x b
  refine ⟨a,zero,b,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = x := smem.mp hd
  rw [e]
  refine ⟨?_,mem0 (n+1),?_⟩ <;> simp [a,tm,x]

theorem B23 : Avoids (fun x : S => ¬(∃ a b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(x ∈ᵥ a ∧ x ∈ᵥ d ∧ b ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let c := sing x
  let b := sing c
  let a := triple x c b
  refine ⟨a,b,c,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = c := smem.mp hd
  rw [e]
  simp [a,tm,c,x,smem]

theorem B24 : Avoids (fun x : S => ¬(∃ a b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(x ∈ᵥ a ∧ x = d ∧ b ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let c := x
  let b := sing c
  let a := triple x c b
  refine ⟨a,b,c,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = c := smem.mp hd
  rw [e]
  simp [a,tm,c,x]

theorem B25 : Avoids (fun x : S => ¬(∃ a b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(x ∈ᵥ d ∧ b ∈ᵥ a ∧ c ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let c := sing x
  let b := sing c
  let a := triple x c b
  refine ⟨a,b,c,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = c := smem.mp hd
  rw [e]
  simp [a,tm,c,x,smem]

theorem B26 : Avoids (fun x : S => ¬(∃ a b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(x ∈ᵥ d ∧ b ∈ᵥ a ∧ d ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let c := sing x
  let b := sing c
  let a := triple x c b
  refine ⟨a,b,c,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = c := smem.mp hd
  rw [e]
  simp [a,tm,c,x,smem]

theorem B27 : Avoids (fun x : S => ¬(∃ a b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(x = d ∧ b ∈ᵥ a ∧ c ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let c := x
  let b := sing c
  let a := triple x c b
  refine ⟨a,b,c,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = c := smem.mp hd
  rw [e]
  simp [a,tm,c,x]

theorem B28 : Avoids (fun x : S => ¬(∃ a b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ ¬(x = d ∧ b ∈ᵥ a ∧ d ∈ᵥ a)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  apply Classical.not_not.mpr
  let c := x
  let b := sing c
  let a := triple x c b
  refine ⟨a,b,c,self_s _,guarded.mpr ?_⟩
  intro d hd
  have e : d = c := smem.mp hd
  rw [e]
  simp [a,tm,c,x]

theorem B29 : Avoids (fun x : S => ∃ a, ¬(∃ b, x ∈ᵥ b ∧ ¬(∃ c, c ∈ᵥ a ∧ c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ b ∧ d ∈ᵥ c)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  refine ⟨succ x,guarded.mpr ?_⟩
  intro b hb
  obtain ⟨c,⟨hc,hcb⟩,hmin⟩ := minimal (fun t => t ∈ᵥ succ x ∧ t ∈ᵥ b) x ⟨step _,hb⟩
  refine ⟨c,hc,hcb,?_⟩
  rintro ⟨d,db,dc⟩
  exact hmin d (.single dc) ⟨transitive (n+3) dc hc,db⟩

theorem B30 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, x ∈ᵥ a ∧ x ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ ¬(b ∈ᵥ c)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  obtain ⟨u,v,ne,h1,h2⟩ := two_links (S := S) n
  let a := add x (add u (add v (pair (sing u) (sing v))))
  refine ⟨a,unrestricted.mpr ?_⟩
  intro b
  obtain ⟨w,h,hn⟩ := avoid_one ne b
  have hw : x ∈ᵥ w := by rcases h with rfl | rfl <;> assumption
  refine ⟨sing w,w,?_,hw,?_,self_s _,?_⟩
  all_goals first | exact fun e => hn (smem.mp e) | (rcases h with rfl | rfl <;> simp [a,insert_iff,pmem,x])

theorem B31 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, x ∈ᵥ c ∧ c ∈ᵥ a ∧ c ∈ᵥ d ∧ d ∈ᵥ a ∧ ¬(b = c)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  obtain ⟨u,v,ne,h1,h2⟩ := two_links (S := S) n
  let a := add x (add u (add v (pair (sing u) (sing v))))
  refine ⟨a,unrestricted.mpr ?_⟩
  intro b
  obtain ⟨w,h,hn⟩ := avoid_one ne b
  have hw : x ∈ᵥ w := by rcases h with rfl | rfl <;> assumption
  refine ⟨w,sing w,hw,?_,self_s _,?_,hn⟩
  all_goals first | exact fun e => hn (smem.mp e) | (rcases h with rfl | rfl <;> simp [a,insert_iff,pmem,x])

theorem B32 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, x ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ a ∧ d ∈ᵥ c ∧ ¬(b ∈ᵥ c)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  obtain ⟨u,v,ne,h1,h2⟩ := two_links (S := S) n
  let a := add x (add u (add v (pair (sing u) (sing v))))
  refine ⟨a,unrestricted.mpr ?_⟩
  intro b
  obtain ⟨w,h,hn⟩ := avoid_one ne b
  have hw : x ∈ᵥ w := by rcases h with rfl | rfl <;> assumption
  refine ⟨sing w,w,hw,?_,?_,self_s _,?_⟩
  all_goals first | exact fun e => hn (smem.mp e) | (rcases h with rfl | rfl <;> simp [a,insert_iff,pmem,x])

theorem B33 : Avoids (fun x : S => ∃ a, ¬(∃ b, a ∈ᵥ b ∧ ¬(∃ c d, a ∈ᵥ c ∧ c ∈ᵥ x ∧ d ∈ᵥ a ∧ ¬(b ∈ᵥ x)))) := by
  apply never
  intro n
  rintro ⟨a,h⟩
  have rule := guarded.mp h
  obtain ⟨c,d,ac,cx,_,_⟩ := rule (sing a) (self_s a)
  obtain ⟨_,_,_,_,_,contra⟩ := rule c ac
  exact contra (cx)

theorem B34 : Avoids (fun x : S => ∃ a, ¬(∃ b, a ∈ᵥ b ∧ ¬(∃ c d, a ∈ᵥ c ∧ c ∈ᵥ d ∧ d ∈ᵥ x ∧ ¬(b ∈ᵥ x)))) := by
  apply never
  intro n
  rintro ⟨a,h⟩
  have rule := guarded.mp h
  obtain ⟨c,d,ac,cd,dx,_⟩ := rule (sing a) (self_s a)
  obtain ⟨_,_,_,_,_,contra⟩ := rule c ac
  exact contra (transitive (n+2) cd dx)

theorem B35 : Avoids (fun x : S => ∃ a, ¬(∃ b, a ∈ᵥ b ∧ ¬(∃ c d, a ∈ᵥ d ∧ c ∈ᵥ x ∧ d ∈ᵥ c ∧ ¬(b ∈ᵥ x)))) := by
  apply never
  intro n
  rintro ⟨a,h⟩
  have rule := guarded.mp h
  obtain ⟨c,d,ad,cx,dc,_⟩ := rule (sing a) (self_s a)
  obtain ⟨_,_,_,_,_,contra⟩ := rule d ad
  exact contra (transitive (n+2) dc cx)

theorem B36 : Avoids (fun x : S => ∃ a, x ∈ᵥ a ∧ ¬(∃ b, ¬(∃ c d, x ∈ᵥ d ∧ c ∈ᵥ a ∧ d ∈ᵥ c ∧ ¬(b ∈ᵥ c)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  obtain ⟨u,v,ne,h1,h2⟩ := two_links (S := S) n
  let a := add x (add u (add v (pair (sing u) (sing v))))
  refine ⟨a,(insert_iff _ _ _).mpr (.inl rfl),unrestricted.mpr ?_⟩
  intro b
  obtain ⟨w,h,hn⟩ := avoid_one ne b
  have hw : x ∈ᵥ w := by rcases h with rfl | rfl <;> assumption
  refine ⟨sing w,w,hw,?_,self_s _,?_⟩
  all_goals first | exact fun e => hn (smem.mp e) | (rcases h with rfl | rfl <;> simp [a,insert_iff,pmem,x])

theorem B37 : Avoids (fun x : S => ∃ a, ¬(∃ b c, x ∈ᵥ c ∧ ¬(∃ d, a ∈ᵥ d ∧ d ∈ᵥ c ∧ ¬(b ∈ᵥ c ∧ d ∈ᵥ b)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,h⟩
  have rel : a ∈ᵥ x := by
    apply Classical.byContradiction
    intro bad
    apply h
    refine ⟨zero,sing x,self_s _,?_⟩
    rintro ⟨d,wd,dc,_⟩
    exact bad ((smem.mp dc) ▸ wd)
  apply h
  refine ⟨sing x,pair x (sing x),fst_p _ _,?_⟩
  rintro ⟨d,wd,dc,no⟩
  rcases pmem.mp dc with hd|hd
  · apply no
    exact ⟨snd_p _ _,smem.mpr hd⟩
  · rw [hd] at wd
    have e := smem.mp wd
    exact ir x (e ▸ rel)

theorem B38 : Avoids (fun x : S => ∃ a, ¬(∃ b c, a ∈ᵥ c ∧ ¬(∃ d, x ∈ᵥ d ∧ d ∈ᵥ c ∧ ¬(b ∈ᵥ c ∧ d ∈ᵥ b)))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,h⟩
  have rel : x ∈ᵥ a := by
    apply Classical.byContradiction
    intro bad
    apply h
    refine ⟨zero,sing a,self_s _,?_⟩
    rintro ⟨d,wd,dc,_⟩
    exact bad ((smem.mp dc) ▸ wd)
  apply h
  refine ⟨sing a,pair a (sing a),fst_p _ _,?_⟩
  rintro ⟨d,wd,dc,no⟩
  rcases pmem.mp dc with hd|hd
  · apply no
    exact ⟨snd_p _ _,smem.mpr hd⟩
  · rw [hd] at wd
    have e := smem.mp wd
    exact ir a (e ▸ rel)

theorem B39 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, x ∈ᵥ d ∧ b ∈ᵥ a ∧ d ∈ᵥ a ∧ d ∈ᵥ b ∧ ¬(c = d)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  obtain ⟨u,v,ne,h1,h2⟩ := two_links (S := S) n
  let b := pair u v
  let a := add b b
  refine ⟨a,b,unrestricted.mpr ?_⟩
  intro c
  obtain ⟨d,h,hn⟩ := avoid_one ne c
  have hd : x ∈ᵥ d := by rcases h with rfl | rfl <;> assumption
  have db : d ∈ᵥ b := pmem.mpr h
  exact ⟨d,hd,(insert_iff _ _ _).mpr (.inl rfl),(insert_iff _ _ _).mpr (.inr db),db,hn⟩

theorem B40 : Avoids (fun x : S => ∃ a b, ¬(∃ c, a ∈ᵥ c ∧ ¬(∃ d, a ∈ᵥ d ∧ b ∈ᵥ a ∧ d ∈ᵥ x ∧ ¬(c ∈ᵥ x)))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have rule := guarded.mp h
  obtain ⟨d,ad,_,dx,_⟩ := rule (sing a) (self_s a)
  obtain ⟨_,_,_,_,contra⟩ := rule d ad
  exact contra (dx)

theorem B41 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, ¬(∃ d, x ∈ᵥ d ∧ d ∈ᵥ a ∧ d ∈ᵥ b ∧ ¬(c = d)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  obtain ⟨u,v,ne,h1,h2⟩ := two_links (S := S) n
  let b := pair u v
  let a := add b b
  refine ⟨a,b,(insert_iff _ _ _).mpr (.inl rfl),unrestricted.mpr ?_⟩
  intro c
  obtain ⟨d,h,hn⟩ := avoid_one ne c
  have hd : x ∈ᵥ d := by rcases h with rfl | rfl <;> assumption
  have db : d ∈ᵥ b := pmem.mpr h
  exact ⟨d,hd,(insert_iff _ _ _).mpr (.inr db),db,hn⟩

theorem B42 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, a ∈ᵥ c ∧ ¬(∃ d, a ∈ᵥ d ∧ d ∈ᵥ x ∧ ¬(c ∈ᵥ x)))) := by
  apply never
  intro n
  rintro ⟨a,b,hb,h⟩
  have rule := guarded.mp h
  obtain ⟨d,ad,dx,_⟩ := rule (sing a) (self_s a)
  obtain ⟨_,_,_,contra⟩ := rule d ad
  exact contra (dx)

theorem B43 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a ∧ ¬(x ∈ᵥ a)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let a := orbit (zero : S) sing
  have ht := start_in (zero : S) sing
  have hx : ¬x ∈ᵥ a := fun h => (avoid_orbit n h).1 rfl
  refine ⟨a,zero,ht,guarded.mpr ?_⟩
  intro c hc
  exact ⟨sing c,self_s _,next_in hc,hx⟩

theorem B44 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a ∧ ¬(x ∈ᵥ c)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let a := orbit (zero : S) sing
  have ht := start_in (zero : S) sing
  have hx : ¬x ∈ᵥ a := fun h => (avoid_orbit n h).1 rfl
  refine ⟨a,zero,ht,guarded.mpr ?_⟩
  intro c hc
  exact ⟨sing c,self_s _,next_in hc,(avoid_orbit n hc).2⟩

theorem B45 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a ∧ ¬(x = c)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let a := orbit (zero : S) sing
  have ht := start_in (zero : S) sing
  have hx : ¬x ∈ᵥ a := fun h => (avoid_orbit n h).1 rfl
  refine ⟨a,zero,ht,guarded.mpr ?_⟩
  intro c hc
  exact ⟨sing c,self_s _,next_in hc,(avoid_orbit n hc).1.symm⟩

theorem B46 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a ∧ ¬(x ∈ᵥ d)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let a := orbit (zero : S) sing
  have ht := start_in (zero : S) sing
  have hx : ¬x ∈ᵥ a := fun h => (avoid_orbit n h).1 rfl
  refine ⟨a,zero,ht,guarded.mpr ?_⟩
  intro c hc
  exact ⟨sing c,self_s _,next_in hc,(avoid_orbit n (next_in hc)).2⟩

theorem B47 : Avoids (fun x : S => ∃ a b c, ¬(∃ d, ¬(x ∈ᵥ b ∧ b ∈ᵥ c ∧ c ∈ᵥ a ∧ ¬(x ∈ᵥ d ∧ d ∈ᵥ a)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let b := sing x
  let c := sing b
  let a := sing c
  refine ⟨a,b,c,unrestricted.mpr ?_⟩
  intro d
  refine ⟨self_s _,self_s _,self_s _,?_⟩
  rintro ⟨dx,da⟩
  rw [smem.mp da] at dx
  exact apart x (smem.mp dx)

theorem B48 : Avoids (fun x : S => ∃ a b c, ¬(∃ d, ¬(x ∈ᵥ c ∧ b ∈ᵥ x ∧ c ∈ᵥ a ∧ ¬(b ∈ᵥ d ∧ d ∈ᵥ a)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let b := sing x
  let a := sing b
  refine ⟨a,zero,b,unrestricted.mpr ?_⟩
  intro d
  refine ⟨self_s _,mem0 (n+1),self_s _,?_⟩
  rintro ⟨zd,da⟩
  rw [smem.mp da] at zd
  exact nz n (smem.mp zd).symm

theorem B49 : Avoids (fun x : S => ∃ a b c, ¬(∃ d, ¬(x ∈ᵥ c ∧ b ∈ᵥ a ∧ c ∈ᵥ b ∧ ¬(x ∈ᵥ d ∧ d ∈ᵥ a)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let b := sing x
  let c := sing b
  let a := sing c
  refine ⟨a,c,b,unrestricted.mpr ?_⟩
  intro d
  refine ⟨self_s _,self_s _,self_s _,?_⟩
  rintro ⟨dx,da⟩
  rw [smem.mp da] at dx
  exact apart x (smem.mp dx)

theorem B50 : Avoids (fun x : S => ∃ a b c, ¬(∃ d, x ∈ᵥ d ∧ ¬(x ∈ᵥ b ∧ b ∈ᵥ c ∧ c ∈ᵥ a ∧ ¬(d ∈ᵥ a)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let b := sing x
  let c := sing b
  let a := sing c
  refine ⟨a,b,c,guarded.mpr ?_⟩
  intro d dx
  refine ⟨self_s _,self_s _,self_s _,?_⟩
  intro da
  rw [smem.mp da] at dx
  exact apart x (smem.mp dx)

theorem B51 : Avoids (fun x : S => ∃ a b c, ¬(∃ d, x ∈ᵥ d ∧ ¬(x ∈ᵥ c ∧ b ∈ᵥ a ∧ c ∈ᵥ b ∧ ¬(d ∈ᵥ a)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let b := sing x
  let c := sing b
  let a := sing c
  refine ⟨a,c,b,guarded.mpr ?_⟩
  intro d dx
  refine ⟨self_s _,self_s _,self_s _,?_⟩
  intro da
  rw [smem.mp da] at dx
  exact apart x (smem.mp dx)

theorem B52 : Avoids (fun x : S => ∃ a b c, ¬(∃ d, b ∈ᵥ d ∧ ¬(x ∈ᵥ b ∧ b ∈ᵥ c ∧ c ∈ᵥ a ∧ ¬(a = d)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let b := sing x
  let c := sing b
  let a := sing c
  refine ⟨a,b,c,guarded.mpr ?_⟩
  intro d bd
  refine ⟨self_s _,self_s _,self_s _,?_⟩
  intro ad
  rw [← ad] at bd
  exact apart b (smem.mp bd)

theorem B53 : Avoids (fun x : S => ∃ a b c, ¬(∃ d, c ∈ᵥ d ∧ ¬(x ∈ᵥ b ∧ b ∈ᵥ a ∧ c ∈ᵥ x ∧ ¬(d ∈ᵥ a)))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let b := sing x
  let a := sing b
  refine ⟨a,b,zero,guarded.mpr ?_⟩
  intro d zd
  refine ⟨self_s _,self_s _,mem0 (n+1),?_⟩
  intro da
  rw [smem.mp da] at zd
  exact nz n (smem.mp zd).symm

theorem B54 : Avoids (fun x : S => ∃ a b c, ¬(∃ d, c ∈ᵥ d ∧ ¬(a ∈ᵥ x ∧ b ∈ᵥ a ∧ c ∈ᵥ b ∧ ¬(d ∈ᵥ x)))) := by
  apply never
  intro n
  rintro ⟨a,b,c,h⟩
  have rule := guarded.mp h
  obtain ⟨ax,ba,cb,_⟩ := rule (sing c) (self_s c)
  obtain ⟨_,_,_,contra⟩ := rule b cb
  exact contra (transitive (n+2) ba ax)

theorem B55 : Avoids (fun x : S => ∃ a b c, ¬(∃ d, c ∈ᵥ d ∧ ¬(a ∈ᵥ b ∧ b ∈ᵥ x ∧ c ∈ᵥ a ∧ ¬(d ∈ᵥ x)))) := by
  apply never
  intro n
  rintro ⟨a,b,c,h⟩
  have rule := guarded.mp h
  obtain ⟨ab,bx,ca,_⟩ := rule (sing c) (self_s c)
  obtain ⟨_,_,_,contra⟩ := rule a ca
  exact contra (transitive (n+2) ab bx)

theorem B56 : Avoids (fun x : S => ∃ a b c, b ∈ᵥ x ∧ ¬(∃ d, c ∈ᵥ d ∧ ¬(a ∈ᵥ b ∧ c ∈ᵥ a ∧ ¬(d ∈ᵥ x)))) := by
  apply never
  intro n
  rintro ⟨a,b,c,bx,h⟩
  have rule := guarded.mp h
  obtain ⟨ab,ca,_⟩ := rule (sing c) (self_s c)
  obtain ⟨_,_,contra⟩ := rule a ca
  exact contra (transitive (n+2) ab bx)

theorem B57 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(a ∈ᵥ b ∧ c ∈ᵥ x) ∧ ¬(∃ d, x ∈ᵥ a ∧ b ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h x
  have bad := ir x
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B58 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(a ∈ᵥ b ∧ c ∈ᵥ a) ∧ ¬(∃ d, x ∈ᵥ a ∧ b ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B59 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(a ∈ᵥ b ∧ c ∈ᵥ b) ∧ ¬(∃ d, x ∈ᵥ a ∧ b ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h b
  have bad := ir b
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B60 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(b ∈ᵥ a ∧ c ∈ᵥ x) ∧ ¬(∃ d, x ∈ᵥ a ∧ a ∈ᵥ b ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h x
  have bad := ir x
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B61 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(b ∈ᵥ a ∧ c ∈ᵥ a) ∧ ¬(∃ d, x ∈ᵥ a ∧ a ∈ᵥ b ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B62 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(b ∈ᵥ a ∧ c ∈ᵥ b) ∧ ¬(∃ d, x ∈ᵥ a ∧ a ∈ᵥ b ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h b
  have bad := ir b
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B63 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(x ∈ᵥ a ∧ a ∈ᵥ b ∧ c ∈ᵥ x) ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h x
  have bad := ir x
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B64 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(x ∈ᵥ a ∧ a ∈ᵥ b ∧ c ∈ᵥ a) ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B65 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(x ∈ᵥ a ∧ a ∈ᵥ b ∧ c ∈ᵥ b) ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h b
  have bad := ir b
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B66 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(x ∈ᵥ b ∧ a ∈ᵥ b ∧ c ∈ᵥ x) ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h x
  have bad := ir x
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B67 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(x ∈ᵥ b ∧ a ∈ᵥ b ∧ c ∈ᵥ a) ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B68 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(x ∈ᵥ b ∧ a ∈ᵥ b ∧ c ∈ᵥ b) ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ c))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h b
  have bad := ir b
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B69 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, a ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(x ∈ᵥ a ∧ b ∈ᵥ a ∧ c ∈ᵥ x))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h x
  have bad := ir x
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B70 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, a ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(x ∈ᵥ a ∧ b ∈ᵥ a ∧ c ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B71 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, a ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(x ∈ᵥ a ∧ b ∈ᵥ a ∧ c ∈ᵥ b))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h b
  have bad := ir b
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B72 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, a ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(x ∈ᵥ b ∧ b ∈ᵥ a ∧ c ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B73 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(x ∈ᵥ a ∧ a ∈ᵥ b ∧ c ∈ᵥ x))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h x
  have bad := ir x
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B74 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(x ∈ᵥ a ∧ a ∈ᵥ b ∧ c ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B75 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, x ∈ᵥ a ∧ a ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ x))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h x
  have bad := ir x
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B76 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, x ∈ᵥ a ∧ a ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B77 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, x ∈ᵥ a ∧ b ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(a ∈ᵥ b ∧ c ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B78 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, x ∈ᵥ b ∧ a ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ x))) := by
  apply never
  intro n
  let x : S := num (n+2)
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h x
  have bad := ir x
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B79 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, x ∈ᵥ b ∧ a ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B80 : Avoids (fun x : S => ∃ a b, ¬(∃ c, ¬(∃ d, x ∈ᵥ b ∧ b ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(a ∈ᵥ b ∧ c ∈ᵥ a))) := by
  apply never
  intro n
  rintro ⟨a,b,h⟩
  have h₀ := alternatives h zero
  have hY := alternatives h a
  have bad := ir a
  have none := @empty S _
  have cyc := @cycle S _
  grind

theorem B81 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a)) ∧ ¬(x ∈ᵥ a)) := by
  apply always
  intro n
  let x : S := num (n+2)
  let a := orbit (zero : S) sing
  have ht := start_in (zero : S) sing
  have hx : ¬x ∈ᵥ a := fun h => (avoid_orbit n h).1 rfl
  refine ⟨a,zero,ht,guarded.mpr ?_,hx⟩
  intro c hc
  exact ⟨sing c,self_s _,next_in hc⟩

theorem B82 : Avoids (fun x : S => ∃ a b, b ∈ᵥ a ∧ ¬(x ∈ᵥ a) ∧ ¬(∃ c, c ∈ᵥ a ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a))) := by
  apply always
  intro n
  let x : S := num (n+2)
  let a := orbit (zero : S) sing
  have ht := start_in (zero : S) sing
  have hx : ¬x ∈ᵥ a := fun h => (avoid_orbit n h).1 rfl
  refine ⟨a,zero,ht,hx,guarded.mpr ?_⟩
  intro c hc
  exact ⟨sing c,self_s _,next_in hc⟩

-- Transport cases.

theorem M0 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, c ∈ᵥ b ∧ d ∈ᵥ c ∧ ¬(x = a)) ∧ ¬(b ∈ᵥ a))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onAnd id (onNot hm.1.mpr)))))))) (onNot (hm.2 _))))))))

theorem M1 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c d, c ∈ᵥ b ∧ d ∈ᵥ c ∧ ¬(x = a)))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onAnd id (onNot hm.1.mpr))))))))))))))

theorem M2 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ x ∧ ¬(a ∈ᵥ x) ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M3 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ x ∧ ¬(a ∈ᵥ x) ∧ ¬(∃ d, b ∈ᵥ d ∧ d ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M4 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ x ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ b) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (fun h => ins.mpr (.inr h))))))))))))))

theorem M5 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ x ∧ ¬(∃ d, b ∈ᵥ d ∧ d ∈ᵥ a) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (fun h => ins.mpr (.inr h))))))))))))))

theorem M6 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, ¬(¬(x = c ∧ a ∈ᵥ c) ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onAnd (onNot (onAnd hm.1.mp (hm.2 _))) (onNot (onSome (fun _ => (onAnd id id))))))))))))))

theorem M7 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, ¬(¬(x = c ∧ a ∈ᵥ c) ∧ ¬(∃ d, b ∈ᵥ d ∧ d ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onAnd (onNot (onAnd hm.1.mp (hm.2 _))) (onNot (onSome (fun _ => (onAnd id id))))))))))))))

theorem M8 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, a ∈ᵥ c ∧ ¬(¬(x = c) ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onAnd (hm.2 _) (onNot (onAnd (onNot hm.1.mp) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M9 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, a ∈ᵥ c ∧ ¬(¬(x = c) ∧ ¬(∃ d, b ∈ᵥ d ∧ d ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onAnd (hm.2 _) (onNot (onAnd (onNot hm.1.mp) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M10 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, ¬(¬(∃ d, c ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(x = b ∧ a ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onSome (fun _ => (onNot (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (onAnd hm.1.mp (hm.2 _)))))))))))))

theorem M11 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, ¬(¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a) ∧ ¬(x = b ∧ a ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onSome (fun _ => (onNot (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (onAnd hm.1.mp (hm.2 _)))))))))))))

theorem M12 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, a ∈ᵥ b ∧ ¬(¬(∃ d, c ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(x = b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onSome (fun _ => (onAnd (hm.2 _) (onNot (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot hm.1.mp))))))))))))

theorem M13 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, a ∈ᵥ b ∧ ¬(¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a) ∧ ¬(x = b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onSome (fun _ => (onAnd (hm.2 _) (onNot (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot hm.1.mp))))))))))))

theorem M14 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, ¬(∃ d, d ∈ᵥ x ∧ ¬(a ∈ᵥ x) ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onAnd id id)))))))))))))))

theorem M15 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, ¬(∃ d, d ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ b) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onAnd (onNot (onAnd id id)) (onNot (fun h => ins.mpr (.inr h))))))))))))))))

theorem M16 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ x ∧ ¬(a ∈ᵥ x) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot id)))))))))))))))

theorem M17 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ x ∧ ¬(b ∈ᵥ a) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onAnd (onNot id) (onNot (fun h => ins.mpr (.inr h)))))))))))))))))

theorem M18 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c d, ¬(¬(x = d ∧ a ∈ᵥ d) ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onAnd (onNot (onAnd hm.1.mp (hm.2 _))) (onNot (onAnd id id))))))))))))))

theorem M19 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c d, ¬(¬(c ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(x = b ∧ a ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onSome (fun _ => (onSome (fun _ => (onNot (onAnd (onNot (onAnd id id)) (onNot (onAnd hm.1.mp (hm.2 _)))))))))))))))

theorem M20 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c d, a ∈ᵥ d ∧ ¬(¬(x = d) ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onAnd (hm.2 _) (onNot (onAnd (onNot hm.1.mp) (onNot (onAnd id id)))))))))))))))

theorem M21 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c d, d ∈ᵥ c ∧ ¬(¬(c ∈ᵥ a) ∧ ¬(x = b ∧ a ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd (onNot id) (onNot (onAnd hm.1.mp (hm.2 _))))))))))))))))

theorem M22 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c d, a ∈ᵥ b ∧ ¬(¬(c ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(x = b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onSome (fun _ => (onSome (fun _ => (onAnd (hm.2 _) (onNot (onAnd (onNot (onAnd id id)) (onNot hm.1.mp))))))))))))))

theorem M23 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c d, d ∈ᵥ b ∧ ¬(¬(x = c ∧ a ∈ᵥ c) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onSome (fun _ => (onAnd id (onNot (onAnd (onNot (onAnd hm.1.mp (hm.2 _))) (onNot id))))))))))))))

theorem M24 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c d, a ∈ᵥ b ∧ d ∈ᵥ c ∧ ¬(¬(c ∈ᵥ a) ∧ ¬(x = b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onSome (fun _ => (onSome (fun _ => (onAnd (hm.2 _) (onAnd id (onNot (onAnd (onNot id) (onNot hm.1.mp)))))))))))))))

theorem M25 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c d, a ∈ᵥ c ∧ d ∈ᵥ b ∧ ¬(¬(x = c) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onNot (onSome (fun _ => (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onSome (fun _ => (onAnd (hm.2 _) (onAnd id (onNot (onAnd (onNot hm.1.mp) (onNot id)))))))))))))))

theorem M26 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(x = b ∧ ¬(a ∈ᵥ b) ∧ ¬(∃ d, c ∈ᵥ a ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onAnd hm.1.mpr (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M27 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(x = b ∧ ¬(a ∈ᵥ b) ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onAnd hm.1.mpr (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M28 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(b ∈ᵥ x ∧ ¬(a ∈ᵥ x) ∧ ¬(∃ d, c ∈ᵥ a ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onAnd hm.mpr (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M29 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(b ∈ᵥ x ∧ ¬(a ∈ᵥ x) ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onAnd hm.mpr (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M30 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ x ∧ ¬(∃ c, ¬(¬(a ∈ᵥ x) ∧ ¬(∃ d, c ∈ᵥ a ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onNot (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M31 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ x ∧ ¬(∃ c, ¬(¬(a ∈ᵥ x) ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onNot (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M32 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(x = a ∧ ¬(∃ d, c ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onSome (fun _ => (onNot (onSome (fun _ => (onNot (onAnd hm.1.mpr (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (hm.2 _)))))))))))))

theorem M33 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(x = a ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ b) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onSome (fun _ => (onNot (onSome (fun _ => (onNot (onAnd hm.1.mpr (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (hm.2 _)))))))))))))

theorem M34 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(b ∈ᵥ x ∧ ¬(∃ d, c ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onAnd hm.mpr (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (fun h => ins.mpr (.inr h))))))))))))))

theorem M35 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(b ∈ᵥ x ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onAnd hm.mpr (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (fun h => ins.mpr (.inr h))))))))))))))

theorem M36 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ x ∧ ¬(∃ c, ¬(¬(∃ d, c ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onNot (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (fun h => ins.mpr (.inr h))))))))))))))

theorem M37 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ x ∧ ¬(∃ c, ¬(¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onNot (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (fun h => ins.mpr (.inr h))))))))))))))

theorem M38 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, ¬(x = b ∧ ¬(a ∈ᵥ b) ∧ ¬(c ∈ᵥ a ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd hm.1.mpr (onAnd (onNot (hm.2 _)) (onNot (onAnd id id)))))))))))))))

theorem M39 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, ¬(b ∈ᵥ x ∧ ¬(a ∈ᵥ x) ∧ ¬(c ∈ᵥ a ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd hm.mpr (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onAnd id id)))))))))))))))

theorem M40 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, ¬(x = a ∧ ¬(c ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd hm.1.mpr (onAnd (onNot (onAnd id id)) (onNot (hm.2 _)))))))))))))))

theorem M41 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, ¬(b ∈ᵥ x ∧ ¬(c ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd hm.mpr (onAnd (onNot (onAnd id id)) (onNot (fun h => ins.mpr (.inr h))))))))))))))))

theorem M42 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, d ∈ᵥ c ∧ ¬(x = a ∧ ¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd hm.1.mpr (onAnd (onNot id) (onNot (hm.2 _))))))))))))))))

theorem M43 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, d ∈ᵥ c ∧ ¬(x = b ∧ ¬(a ∈ᵥ b) ∧ ¬(c ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd hm.1.mpr (onAnd (onNot (hm.2 _)) (onNot id)))))))))))))))

theorem M44 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, d ∈ᵥ c ∧ ¬(b ∈ᵥ x ∧ ¬(a ∈ᵥ x) ∧ ¬(c ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd hm.mpr (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot id)))))))))))))))

theorem M45 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, d ∈ᵥ c ∧ ¬(b ∈ᵥ x ∧ ¬(c ∈ᵥ a) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd hm.mpr (onAnd (onNot id) (onNot (fun h => ins.mpr (.inr h)))))))))))))))))

theorem M46 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ x ∧ ¬(∃ c d, ¬(¬(a ∈ᵥ x) ∧ ¬(c ∈ᵥ a ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onAnd id id)))))))))))))))

theorem M47 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ x ∧ ¬(∃ c d, ¬(¬(c ∈ᵥ a ∧ d ∈ᵥ c) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd (onNot (onAnd id id)) (onNot (fun h => ins.mpr (.inr h))))))))))))))))

theorem M48 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ x ∧ ¬(∃ c d, d ∈ᵥ c ∧ ¬(¬(a ∈ᵥ x) ∧ ¬(c ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot id)))))))))))))))

theorem M49 : Avoids (fun x : S => ¬(∃ a b, b ∈ᵥ x ∧ ¬(∃ c d, d ∈ᵥ c ∧ ¬(¬(c ∈ᵥ a) ∧ ¬(a ∈ᵥ x))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd (onNot id) (onNot (fun h => ins.mpr (.inr h)))))))))))))))))

theorem M50 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(b ∈ᵥ a) ∧ ¬(∃ d, x = a ∧ c ∈ᵥ b ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onAnd hm.1.mp (onAnd id id)))))))))))))))

theorem M51 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(b ∈ᵥ a) ∧ ¬(∃ d, x = a ∧ c ∈ᵥ d ∧ d ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onAnd hm.1.mp (onAnd id id)))))))))))))))

theorem M52 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(x = a ∧ b ∈ᵥ a) ∧ ¬(∃ d, c ∈ᵥ b ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (onAnd (onNot (onAnd hm.1.mp (hm.2 _))) (onNot (onSome (fun _ => (onAnd id id))))))))))))))

theorem M53 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(x = a ∧ b ∈ᵥ a) ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (onAnd (onNot (onAnd hm.1.mp (hm.2 _))) (onNot (onSome (fun _ => (onAnd id id))))))))))))))

theorem M54 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, x = a ∧ ¬(¬(b ∈ᵥ a) ∧ ¬(∃ d, c ∈ᵥ b ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onAnd hm.1.mp (onNot (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M55 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, x = a ∧ ¬(¬(b ∈ᵥ a) ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onAnd hm.1.mp (onNot (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M56 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(∃ d, c ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(x = a ∧ b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (onAnd hm.1.mp (hm.2 _)))))))))))))

theorem M57 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ b) ∧ ¬(x = a ∧ b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (onAnd hm.1.mp (hm.2 _)))))))))))))

theorem M58 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(∃ d, x = a ∧ c ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (onAnd (onNot (onSome (fun _ => (onAnd hm.1.mp (onAnd id id))))) (onNot (hm.2 _))))))))))))

theorem M59 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, ¬(¬(∃ d, x = a ∧ c ∈ᵥ d ∧ d ∈ᵥ b) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onNot (onAnd (onNot (onSome (fun _ => (onAnd hm.1.mp (onAnd id id))))) (onNot (hm.2 _))))))))))))

theorem M60 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, x = a ∧ ¬(¬(∃ d, c ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onAnd hm.1.mp (onNot (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (hm.2 _)))))))))))))

theorem M61 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c, x = a ∧ ¬(¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ b) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onAnd hm.1.mp (onNot (onAnd (onNot (onSome (fun _ => (onAnd id id)))) (onNot (hm.2 _)))))))))))))

theorem M62 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, ¬(¬(b ∈ᵥ a) ∧ ¬(x = a ∧ c ∈ᵥ b ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd (onNot (hm.2 _)) (onNot (onAnd hm.1.mp (onAnd id id)))))))))))))))

theorem M63 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, ¬(¬(x = a ∧ b ∈ᵥ a) ∧ ¬(c ∈ᵥ b ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd (onNot (onAnd hm.1.mp (hm.2 _))) (onNot (onAnd id id))))))))))))))

theorem M64 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, ¬(¬(c ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(x = a ∧ b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd (onNot (onAnd id id)) (onNot (onAnd hm.1.mp (hm.2 _)))))))))))))))

theorem M65 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, ¬(¬(x = a ∧ c ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd (onNot (onAnd hm.1.mp (onAnd id id))) (onNot (hm.2 _))))))))))))))

theorem M66 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, x = a ∧ ¬(¬(b ∈ᵥ a) ∧ ¬(c ∈ᵥ b ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd hm.1.mp (onNot (onAnd (onNot (hm.2 _)) (onNot (onAnd id id)))))))))))))))

theorem M67 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, d ∈ᵥ c ∧ ¬(¬(b ∈ᵥ a) ∧ ¬(x = a ∧ c ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd (onNot (hm.2 _)) (onNot (onAnd hm.1.mp id)))))))))))))))

theorem M68 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, d ∈ᵥ c ∧ ¬(¬(c ∈ᵥ b) ∧ ¬(x = a ∧ b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd (onNot id) (onNot (onAnd hm.1.mp (hm.2 _))))))))))))))))

theorem M69 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, x = a ∧ ¬(¬(c ∈ᵥ b ∧ d ∈ᵥ c) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd hm.1.mp (onNot (onAnd (onNot (onAnd id id)) (onNot (hm.2 _)))))))))))))))

theorem M70 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, d ∈ᵥ c ∧ ¬(¬(x = a ∧ b ∈ᵥ a) ∧ ¬(c ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd (onNot (onAnd hm.1.mp (hm.2 _))) (onNot id))))))))))))))

theorem M71 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, d ∈ᵥ c ∧ ¬(¬(x = a ∧ c ∈ᵥ b) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd (onNot (onAnd hm.1.mp id)) (onNot (hm.2 _)))))))))))))))

theorem M72 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, x = a ∧ d ∈ᵥ c ∧ ¬(¬(b ∈ᵥ a) ∧ ¬(c ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd hm.1.mp (onAnd id (onNot (onAnd (onNot (hm.2 _)) (onNot id)))))))))))))))

theorem M73 : Avoids (fun x : S => ∃ a, ¬(∃ b, ¬(∃ c d, x = a ∧ d ∈ᵥ c ∧ ¬(¬(c ∈ᵥ b) ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (matchSome (r := Grows (num ((n+1)+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onNot (onSome (fun _ => (onSome (fun _ => (onAnd hm.1.mp (onAnd id (onNot (onAnd (onNot id) (onNot (hm.2 _))))))))))))))))

theorem M74 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b, ¬(∃ c d, c ∈ᵥ b ∧ d ∈ᵥ c ∧ ¬(x = a)) ∧ ¬(b ∈ᵥ a)))) := by
  apply downward
  intro n
  exact (onNot (matchSome (r := Grows (num (n+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onAnd id (onNot hm.1.mpr)))))))) (onNot (hm.2 _)))))))))

theorem M75 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ x ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ b))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onAnd id id))))))))))) (onNot (fun h => ins.mpr (.inr h)))))))

theorem M76 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b, ¬(∃ c, c ∈ᵥ x ∧ ¬(∃ d, b ∈ᵥ d ∧ d ∈ᵥ a))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onAnd id id))))))))))) (onNot (fun h => ins.mpr (.inr h)))))))

theorem M77 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(∃ d, d ∈ᵥ b))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onAnd id (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => id))))))))))) (onNot (fun h => ins.mpr (.inr h)))))))

theorem M78 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, ¬(∃ d, d ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ b))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onAnd id id))))))))))) (onNot (fun h => ins.mpr (.inr h)))))))

theorem M79 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ x ∧ ¬(c ∈ᵥ b))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot id))))))))))) (onNot (fun h => ins.mpr (.inr h)))))))

theorem M80 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ x ∧ ¬(b ∈ᵥ a))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot id))))))))))) (onNot (fun h => ins.mpr (.inr h)))))))

theorem M81 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(x = a ∧ ¬(∃ d, c ∈ᵥ b ∧ d ∈ᵥ c))) ∧ ¬(b ∈ᵥ a))) := by
  apply upward
  intro n
  exact (onNot (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onNot (onAnd hm.1.mpr (onNot (onSome (fun _ => (onAnd id id))))))))) (onNot (hm.2 _))))))))

theorem M82 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(x = a ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ b))) ∧ ¬(b ∈ᵥ a))) := by
  apply upward
  intro n
  exact (onNot (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onNot (onAnd hm.1.mpr (onNot (onSome (fun _ => (onAnd id id))))))))) (onNot (hm.2 _))))))))

theorem M83 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(b ∈ᵥ x ∧ ¬(∃ d, c ∈ᵥ a ∧ d ∈ᵥ c))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd (onNot (onSome (fun _ => (onNot (onAnd hm.mpr (onNot (onSome (fun _ => (onAnd id id))))))))) (onNot (fun h => ins.mpr (.inr h)))))))))

theorem M84 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, ¬(b ∈ᵥ x ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd (onNot (onSome (fun _ => (onNot (onAnd hm.mpr (onNot (onSome (fun _ => (onAnd id id))))))))) (onNot (fun h => ins.mpr (.inr h)))))))))

theorem M85 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c, c ∈ᵥ a ∧ ¬(b ∈ᵥ x ∧ ¬(∃ d, d ∈ᵥ c))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd (onNot (onSome (fun _ => (onAnd id (onNot (onAnd hm.mpr (onNot (onSome (fun _ => id))))))))) (onNot (fun h => ins.mpr (.inr h)))))))))

theorem M86 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, ¬(x = a ∧ ¬(c ∈ᵥ b ∧ d ∈ᵥ c))) ∧ ¬(b ∈ᵥ a))) := by
  apply upward
  intro n
  exact (onNot (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd hm.1.mpr (onNot (onAnd id id))))))))) (onNot (hm.2 _))))))))

theorem M87 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, ¬(b ∈ᵥ x ∧ ¬(c ∈ᵥ a ∧ d ∈ᵥ c))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd hm.mpr (onNot (onAnd id id))))))))) (onNot (fun h => ins.mpr (.inr h)))))))))

theorem M88 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, c ∈ᵥ a ∧ ¬(b ∈ᵥ x ∧ ¬(d ∈ᵥ c))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd hm.mpr (onNot id))))))))) (onNot (fun h => ins.mpr (.inr h)))))))))

theorem M89 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, d ∈ᵥ c ∧ ¬(x = a ∧ ¬(c ∈ᵥ b))) ∧ ¬(b ∈ᵥ a))) := by
  apply upward
  intro n
  exact (onNot (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onSome (fun _ => (onAnd (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd hm.1.mpr (onNot id))))))))) (onNot (hm.2 _))))))))

theorem M90 : Avoids (fun x : S => ¬(∃ a b, ¬(∃ c d, d ∈ᵥ c ∧ ¬(b ∈ᵥ x ∧ ¬(c ∈ᵥ a))) ∧ ¬(a ∈ᵥ x))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd hm.mpr (onNot id))))))))) (onNot (fun h => ins.mpr (.inr h)))))))))

theorem M91 : Avoids (fun x : S => ¬(∃ a, ¬(∃ b, ¬(b ∈ᵥ a) ∧ ¬(∃ c d, c ∈ᵥ b ∧ d ∈ᵥ c ∧ ¬(x = a))))) := by
  apply downward
  intro n
  exact (onNot (matchSome (r := Grows (num (n+1))) (growForward _) (fun _ _ hm => (onNot (onSome (fun _ => (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onAnd id (onNot hm.1.mpr)))))))))))))))

theorem M92 : Avoids (fun x : S => ¬(∃ a, ¬(a ∈ᵥ x) ∧ ¬(∃ b, ¬(∃ c, c ∈ᵥ x ∧ ¬(∃ d, b ∈ᵥ a ∧ d ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M93 : Avoids (fun x : S => ¬(∃ a, ¬(a ∈ᵥ x) ∧ ¬(∃ b, ¬(∃ c, c ∈ᵥ x ∧ ¬(∃ d, b ∈ᵥ d ∧ d ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M94 : Avoids (fun x : S => ¬(∃ a, ¬(a ∈ᵥ x) ∧ ¬(∃ b, b ∈ᵥ a ∧ ¬(∃ c, c ∈ᵥ x ∧ ¬(∃ d, d ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onAnd id (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onSome (fun _ => id)))))))))))))))

theorem M95 : Avoids (fun x : S => ¬(∃ a, ¬(a ∈ᵥ x) ∧ ¬(∃ b c, ¬(∃ d, d ∈ᵥ x ∧ ¬(b ∈ᵥ a ∧ c ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onSome (fun _ => (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot (onAnd id id)))))))))))))))

theorem M96 : Avoids (fun x : S => ¬(∃ a, ¬(a ∈ᵥ x) ∧ ¬(∃ b c, b ∈ᵥ a ∧ ¬(∃ d, d ∈ᵥ x ∧ ¬(c ∈ᵥ b))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot id)))))))))))))))

theorem M97 : Avoids (fun x : S => ¬(∃ a, ¬(a ∈ᵥ x) ∧ ¬(∃ b c, c ∈ᵥ b ∧ ¬(∃ d, d ∈ᵥ x ∧ ¬(b ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd hm.mpr (onNot id)))))))))))))))

theorem M98 : Avoids (fun x : S => ¬(∃ a b, ¬(a ∈ᵥ x) ∧ ¬(∃ c, ¬(b ∈ᵥ x ∧ ¬(∃ d, c ∈ᵥ a ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onNot (onAnd hm.mpr (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M99 : Avoids (fun x : S => ¬(∃ a b, ¬(a ∈ᵥ x) ∧ ¬(∃ c, ¬(b ∈ᵥ x ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onNot (onAnd hm.mpr (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M100 : Avoids (fun x : S => ¬(∃ a b, ¬(a ∈ᵥ b) ∧ ¬(∃ c, ¬(x = b ∧ ¬(∃ d, c ∈ᵥ a ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onNot (onAnd hm.1.mpr (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M101 : Avoids (fun x : S => ¬(∃ a b, ¬(a ∈ᵥ b) ∧ ¬(∃ c, ¬(x = b ∧ ¬(∃ d, c ∈ᵥ d ∧ d ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onNot (onAnd hm.1.mpr (onNot (onSome (fun _ => (onAnd id id)))))))))))))))

theorem M102 : Avoids (fun x : S => ¬(∃ a b, ¬(b ∈ᵥ x) ∧ ¬(∃ c, c ∈ᵥ b ∧ ¬(a ∈ᵥ x ∧ ¬(∃ d, d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onSome (fun _ => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onAnd id (onNot (onAnd hm.mpr (onNot (onSome (fun _ => id)))))))))))))))

theorem M103 : Avoids (fun x : S => ¬(∃ a b, ¬(a ∈ᵥ x) ∧ ¬(∃ c d, ¬(b ∈ᵥ x ∧ ¬(c ∈ᵥ a ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd hm.mpr (onNot (onAnd id id)))))))))))))))

theorem M104 : Avoids (fun x : S => ¬(∃ a b, ¬(a ∈ᵥ b) ∧ ¬(∃ c d, ¬(x = b ∧ ¬(c ∈ᵥ a ∧ d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onSome (fun _ => (onNot (onAnd hm.1.mpr (onNot (onAnd id id)))))))))))))))

theorem M105 : Avoids (fun x : S => ¬(∃ a b, ¬(a ∈ᵥ x) ∧ ¬(∃ c d, d ∈ᵥ c ∧ ¬(b ∈ᵥ x ∧ ¬(c ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd hm.mpr (onNot id)))))))))))))))

theorem M106 : Avoids (fun x : S => ¬(∃ a b, ¬(a ∈ᵥ b) ∧ ¬(∃ c d, d ∈ᵥ c ∧ ¬(x = b ∧ ¬(c ∈ᵥ a))))) := by
  apply upward
  intro n
  exact (onNot (onSome (fun _ => (matchSome (r := fun b a => Grows (num ((n+1)+1)) a b) (growBackward (n+1)) (fun _ _ hm => (onAnd (onNot (hm.2 _)) (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd hm.1.mpr (onNot id)))))))))))))))

theorem M107 : Avoids (fun x : S => ¬(∃ a b, ¬(b ∈ᵥ x) ∧ ¬(∃ c d, c ∈ᵥ b ∧ ¬(a ∈ᵥ x ∧ ¬(d ∈ᵥ c))))) := by
  apply upward
  intro n
  exact (onNot (matchSome (r := fun b a => Leaf (num ((n+1)+1)) a b) (leafBackward (n+1)) (fun _ _ hm => (onSome (fun _ => (onAnd (onNot (fun h => ins.mpr (.inr h))) (onNot (onSome (fun _ => (onSome (fun _ => (onAnd id (onNot (onAnd hm.mpr (onNot id)))))))))))))))

end Rayo55
