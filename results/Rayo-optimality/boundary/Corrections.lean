import Boundary

/- Extra cases after correcting the direction of the minimum-element
test in the independent C++ boundary search. All use the original Frame. -/
namespace Rayo55.Boundary
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

theorem noRise (n : Nat) {a : S} (nonempty : ∃ t, t ∈ᵥ a)
    (stepUp : ∀ t, t ∈ᵥ a → t ∈ᵥ num n ∧ ∃ d, d ∈ᵥ a ∧ t ∈ᵥ d) : False := by
  obtain ⟨t,ta⟩ := nonempty
  obtain ⟨b,ba,_,top⟩ := hasMax n (fun v => v ∈ᵥ a) t ta (stepUp t ta).1
  obtain ⟨d,da,bd⟩ := (stepUp b ba).2
  exact top d da (stepUp d da).1 bd

theorem liftMember (n : Nat) {a : S} (ax : a ∈ᵥ num n) (nonempty : ∃ t, t ∈ᵥ a)
    (stepUp : ∀ t, t ∈ᵥ a → ∃ d, d ∈ᵥ a ∧ t ∈ᵥ d) : False :=
  noRise n nonempty fun t ta => ⟨transitive n ta ax,stepUp t ta⟩

theorem simple_ne {x y : S} (xy : x ∈ᵥ y) : x ≠ y := fun e => ir y (e ▸ xy)

def ladder (x : S) : S := orbit (sing x) succ

theorem seedL (x : S) : sing x ∈ᵥ ladder x := start_in _ _
theorem inL {x b : S} (h : b ∈ᵥ ladder x) : x ∈ᵥ b := chain h _ (self_s _)
theorem nextL {x b : S} (h : b ∈ᵥ ladder x) : succ b ∈ᵥ ladder x := next_in h

theorem ladderAway (x a : S) :
    ∃ b, b ≠ a ∧ ¬b ∈ᵥ a ∧ ∀ c, c ∈ᵥ b → x ∈ᵥ c ∧ succ c ∈ᵥ b := by
  let b := orbit (pair a x) succ
  have ab : a ∈ᵥ pair a x := fst_p _ _
  have tb : pair a x ∈ᵥ b := start_in _ _
  refine ⟨b,?_,loop3 ab tb,fun c hc => ⟨chain hc _ (snd_p _ _),next_in hc⟩⟩
  intro e
  rw [e] at tb
  exact cycle ab tb

theorem safeLast (x b : S) (nz : b ≠ zero) :
    ∃ c, c ∈ᵥ b ∧ ∀ d, d ∈ᵥ b → x = c → ¬ x ∈ᵥ d ∧ ¬ c ∈ᵥ d := by
  by_cases e : b = sing x
  · subst b
    exact ⟨x,self_s _,fun d hd _ => by rw [smem.mp hd];exact ⟨ir _,ir _⟩⟩
  · obtain ⟨c,hc,ne⟩ := avoidX nz e
    exact ⟨c,hc,fun _ _ k => (ne k).elim⟩

theorem lawX (x a : S) (h : ∀ b, b ∈ᵥ a → ∃ d, d ∈ᵥ a ∧ b ∈ᵥ d ∧ b = x)
    (ne : ∃ b, b ∈ᵥ a) : False := by
  obtain ⟨b,ba⟩ := ne
  obtain ⟨d,da,bd,bx⟩ := h b ba
  exact simple_ne bd (bx.trans (h d da).choose_spec.2.2.symm)

theorem T400 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (a ∈ᵥ x ∧ d ∈ᵥ a ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ x) ∨ b ∈ᵥ d))) := by
  apply neg
  rintro n ⟨a,h⟩
  have zx : (zero : S) ∈ᵥ num (n+3) := mem0 _
  obtain ⟨t,ax,ta,_⟩ := h zero zero
  refine liftMember _ ax ⟨t,ta⟩ ?_
  intro b ba
  obtain ⟨d,_,da,v⟩ := h b zero
  exact ⟨d,da,(v.resolve_left (fun e => e ba)).resolve_left (fun e => e zx)⟩

theorem T401 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (a ∈ᵥ x ∧ d ∈ᵥ a ∧ (¬(b ∈ᵥ c) ∨ ¬(c ∈ᵥ x) ∨ b ∈ᵥ d))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨d,ax,da,t⟩ := h (num (n+1)) (num (n+2))
  exact lastPair n ax da ((t.resolve_left (fun e => e (step _))).resolve_left (fun e => e (step _)))

theorem T402 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (a ∈ᵥ x ∧ ((d ∈ᵥ a ∧ (¬(b ∈ᵥ a) ∨ b ∈ᵥ d)) ∨ ¬(c ∈ᵥ x)))) := by
  apply neg
  rintro n ⟨a,h⟩
  have zx : (zero : S) ∈ᵥ num (n+3) := mem0 _
  obtain ⟨t,ax,u⟩ := h zero zero
  refine liftMember _ ax ⟨t,(u.resolve_right (fun e => e zx)).1⟩ ?_
  intro b ba
  obtain ⟨d,_,v⟩ := h b zero
  obtain ⟨da,l⟩ := v.resolve_right (fun e => e zx)
  exact ⟨d,da,l.resolve_left (fun e => e ba)⟩

theorem T403 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (a ∈ᵥ x ∧ ((d ∈ᵥ a ∧ (¬(b ∈ᵥ c) ∨ b ∈ᵥ d)) ∨ ¬(c ∈ᵥ x)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨d,ax,t⟩ := h (num (n+1)) (num (n+2))
  obtain ⟨da,v⟩ := t.resolve_right (fun e => e (step _))
  exact lastPair n ax da (v.resolve_left (fun e => e (step _)))

theorem T404 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (a ∈ᵥ x ∧ ((d ∈ᵥ a ∧ (¬(b ∈ᵥ x) ∨ c ∈ᵥ d)) ∨ ¬(c ∈ᵥ b)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨d,ax,t⟩ := h (num (n+2)) (num (n+1))
  obtain ⟨da,v⟩ := t.resolve_right (fun e => e (step _))
  exact lastPair n ax da (v.resolve_left (fun e => e (step _)))

theorem T405 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ d ∈ᵥ x ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ x) ∨ b ∈ᵥ d))) := by
  apply neg
  rintro n ⟨a,h⟩
  have zx : (zero : S) ∈ᵥ num (n+3) := mem0 _
  obtain ⟨t,ta,tx,_⟩ := h zero zero
  obtain ⟨b,ba,_,m⟩ := hasMax (n+3) (fun u => u ∈ᵥ a) t ta tx
  obtain ⟨d,da,dx,v⟩ := h b zero
  exact m d da dx ((v.resolve_left (fun e => e ba)).resolve_left (fun e => e zx))

theorem T406 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ d) ∨ b = c))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨b,ba,xb,_⟩ := h zero zero
  obtain ⟨d,_,xd,v⟩ := h b (num (n+3))
  exact simple_ne xb ((v.resolve_left (fun e => e ba)).resolve_left (fun e => e xd)).symm

theorem T407 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c) ∨ x = b))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨b,ba,xb,_⟩ := h zero zero
  obtain ⟨d,da,_,v⟩ := h b a
  exact simple_ne xb ((v.resolve_left (fun e => e ba)).resolve_left (fun e => e da))

theorem T408 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((a ∈ᵥ b ∧ c ∈ᵥ d) ∨ ¬(c ∈ᵥ a) ∨ ¬(x = b)))) := by
  apply neg
  rintro n ⟨a,h⟩
  let x : S := num (n+3)
  obtain ⟨t,ta,_⟩ := h zero zero
  have up (c) (ca : c ∈ᵥ a) : ∃ d, d ∈ᵥ a ∧ a ∈ᵥ x ∧ c ∈ᵥ d := by
    obtain ⟨d,da,v⟩ := h x c
    exact ⟨d,da,v.resolve_right fun u => u.elim (fun e => e ca) (fun e => e rfl)⟩
  exact liftMember (n+3) (up t ta).choose_spec.2.1 ⟨t,ta⟩
    (fun c ca => ⟨_,(up c ca).choose_spec.1,(up c ca).choose_spec.2.2⟩)

theorem T409 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ c ∧ b ∈ᵥ d) ∨ ¬(b ∈ᵥ a) ∨ ¬(x = c)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨t,ta,_⟩ := h zero zero
  refine noRise (n+3) ⟨t,ta⟩ ?_
  intro b ba
  obtain ⟨d,da,v⟩ := h b (num (n+3))
  obtain ⟨bx,bd⟩ := v.resolve_right fun z => z.elim (fun e => e ba) (fun e => e rfl)
  exact ⟨bx,d,da,bd⟩

theorem T410 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d) ∨ ¬(c ∈ᵥ a) ∨ ¬(x = b)))) := by
  apply pos
  intro n
  let x := (num (n+3) : S)
  refine ⟨ladder x,?_⟩
  intro b c
  by_cases h : c ∈ᵥ ladder x
  · refine ⟨succ c,nextL h,?_⟩
    by_cases e : x = b
    · subst b;exact .inl ⟨inL h,step _⟩
    · exact .inr (.inr e)
  · exact ⟨_,seedL _,.inr (.inl h)⟩

theorem T411 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ d ∈ᵥ c) ∨ ¬(b ∈ᵥ a) ∨ ¬(x = c)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨t,ta,_⟩ := h zero zero
  refine noRise (n+3) ⟨t,ta⟩ ?_
  intro b ba
  obtain ⟨d,da,v⟩ := h b (num (n+3))
  obtain ⟨bd,dx⟩ := v.resolve_right fun z => z.elim (fun e => e ba) (fun e => e rfl)
  exact ⟨transitive _ bd dx,d,da,bd⟩

theorem T412 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x = b) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨t,ta,_⟩ := h zero zero
  refine lawX (num (n+3)) a ?_ ⟨t,ta⟩
  intro b ba
  obtain ⟨d,da,v⟩ := h b a
  obtain ⟨bd,e⟩ := v.resolve_right fun z => z.elim (fun e => e ba) (fun e => e da)
  exact ⟨d,da,bd,e.symm⟩

theorem T413 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x ∈ᵥ b) ∨ ¬(a = c) ∨ ¬(b ∈ᵥ c)))) := by
  apply pos
  intro n
  let x := (num (n+3) : S)
  refine ⟨ladder x,?_⟩
  intro b c
  by_cases t : ladder x = c
  · subst c
    by_cases h : b ∈ᵥ ladder x
    · exact ⟨succ b,nextL h,.inl ⟨step _,inL h⟩⟩
    · exact ⟨_,seedL _,.inr (.inr h)⟩
  · exact ⟨_,seedL _,.inr (.inl t)⟩

theorem T414 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x ∈ᵥ b) ∨ ¬(b = c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x := (num (n+3) : S)
  refine ⟨ladder x,?_⟩
  intro b c
  by_cases t : b = c
  · subst c
    by_cases h : b ∈ᵥ ladder x
    · exact ⟨succ b,nextL h,.inl ⟨step _,inL h⟩⟩
    · exact ⟨_,seedL _,.inr (.inr h)⟩
  · exact ⟨_,seedL _,.inr (.inl t)⟩

theorem T415 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x := (num (n+3) : S)
  refine ⟨ladder x,?_⟩
  intro b c
  by_cases h : b ∈ᵥ ladder x
  · exact ⟨succ b,nextL h,.inl ⟨step _,inL h⟩⟩
  · exact ⟨_,seedL _,.inr (.inl h)⟩

theorem T416 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply pos
  intro n
  let x := (num (n+3) : S)
  refine ⟨ladder x,?_⟩
  intro b c
  by_cases h : b ∈ᵥ ladder x
  · exact ⟨succ b,nextL h,.inl ⟨step _,inL h⟩⟩
  · exact ⟨_,seedL _,.inr (.inl h)⟩

theorem T417 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(b = c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x := (num (n+3) : S)
  refine ⟨ladder x,?_⟩
  intro b c
  by_cases t : b = c
  · subst c
    by_cases h : b ∈ᵥ ladder x
    · exact ⟨succ b,nextL h,.inl ⟨step _,inL h⟩⟩
    · exact ⟨_,seedL _,.inr (.inr h)⟩
  · exact ⟨_,seedL _,.inr (.inl t)⟩

theorem T418 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(b = c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x := (num (n+3) : S)
  refine ⟨ladder x,?_⟩
  intro b c
  by_cases t : b = c
  · subst c
    by_cases h : b ∈ᵥ ladder x
    · exact ⟨succ b,nextL h,.inl ⟨step _,inL h⟩⟩
    · exact ⟨_,seedL _,.inr (.inr h)⟩
  · exact ⟨_,seedL _,.inr (.inl t)⟩

theorem T419 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(b ∈ᵥ a) ∨ ¬(b ∈ᵥ c)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨t,ta,_⟩ := h zero zero
  refine lawX (num (n+3)) a ?_ ⟨t,ta⟩
  intro b ba
  obtain ⟨d,da,v⟩ := h b (sing b)
  obtain ⟨bd,e⟩ := v.resolve_right fun z => z.elim (fun e => e ba) (fun e => e (self_s _))
  exact ⟨d,da,bd,(smem.mp e).symm⟩

theorem T420 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x := (num (n+3) : S)
  refine ⟨ladder x,?_⟩
  intro b c
  by_cases h : b ∈ᵥ ladder x
  · by_cases v : c ∈ᵥ ladder x
    · exact ⟨succ b,nextL h,.inl ⟨step _,inL v⟩⟩
    · exact ⟨_,seedL _,.inr (.inr v)⟩
  · exact ⟨_,seedL _,.inr (.inl h)⟩

theorem T421 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((x = b ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a) ∨ ¬(d ∈ᵥ c)))) := by
  apply neg
  rintro n ⟨a,h⟩
  let x : S := num (n+3)
  have p (b) (ba : b ∈ᵥ a) : x = b ∧ ∃ d, d ∈ᵥ a ∧ x ∈ᵥ d := by
    obtain ⟨d,da,v⟩ := h b a
    obtain ⟨e,xd⟩ := v.resolve_right fun z => z.elim (fun e => e ba) (fun e => e da)
    exact ⟨e,d,da,xd⟩
  obtain ⟨t,ta,_⟩ := h zero zero
  obtain ⟨d,da,xd⟩ := (p t ta).2
  exact simple_ne xd (p d da).1

theorem T422 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((x ∈ᵥ b ∧ x ∈ᵥ d) ∨ ¬(c ∈ᵥ a) ∨ ¬(c ∈ᵥ b)))) := by
  apply neg
  rintro n ⟨a,h⟩
  let x : S := num (n+3)
  have p (c) (ca : c ∈ᵥ a) : x = c ∧ ∃ d, d ∈ᵥ a ∧ x ∈ᵥ d := by
    obtain ⟨d,da,v⟩ := h (sing c) c
    obtain ⟨e,xd⟩ := v.resolve_right fun z => z.elim (fun e => e ca) (fun e => e (self_s _))
    exact ⟨smem.mp e,d,da,xd⟩
  obtain ⟨t,ta,_⟩ := h zero zero
  obtain ⟨d,da,xd⟩ := (p t ta).2
  exact simple_ne xd (p d da).1

theorem T423 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((a ∈ᵥ x ∧ d ∈ᵥ a ∧ (¬(b ∈ᵥ x) ∨ c ∈ᵥ d)) ∨ ¬(c ∈ᵥ b))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨d,v⟩ := h (num (n+2)) (num (n+1))
  obtain ⟨ax,da,t⟩ := v.resolve_right (fun e => e (step _))
  exact lastPair n ax da (t.resolve_left (fun e => e (step _)))

theorem T424 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(b ∈ᵥ c))) ∨ x ∈ᵥ c)) := by
  apply neg
  rintro n ⟨a,h⟩
  let x : S := num (n+3)
  obtain ⟨b,v⟩ := h zero zero
  obtain ⟨ba,xb,_⟩ := v.resolve_right (empty _)
  obtain ⟨d,w⟩ := h b (sing b)
  rcases w with ⟨_,_,u⟩|z
  · exact u.elim (fun e => e ba) (fun e => e (self_s _))
  · exact simple_ne xb (smem.mp z)

theorem T425 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ ¬(c ∈ᵥ d))) ∨ b = c)) := by
  apply neg
  rintro n ⟨a,h⟩
  let x : S := num (n+3)
  obtain ⟨b,v⟩ := h zero (sing zero)
  obtain ⟨ba,xb,_⟩ := v.resolve_right (apart _)
  obtain ⟨d,w⟩ := h b x
  obtain ⟨_,xd,u⟩ := w.resolve_right (simple_ne xb).symm
  exact u.elim (fun e => e ba) (fun e => e xd)

theorem T426 : Larger (fun x : S => ∃ a, ∀ b, ∀ c, ∃ d, ((d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x ∈ᵥ b) ∨ ¬(a = c))) ∨ ¬(b ∈ᵥ c))) := by
  apply pos
  intro n
  let x := (num (n+3) : S)
  refine ⟨ladder x,?_⟩
  intro b c
  by_cases bc : b ∈ᵥ c
  · by_cases e : ladder x = c
    · subst c
      exact ⟨succ b,.inl ⟨nextL bc,.inl ⟨step _,inL bc⟩⟩⟩
    · exact ⟨_,.inl ⟨seedL _,.inr e⟩⟩
  · exact ⟨zero,.inr bc⟩

theorem T427 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ b ∧ (¬(a = c) ∨ ¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ d))) ∨ b ∈ᵥ a)) := by
  apply pos
  intro n
  let a := sing (zero : S)
  refine ⟨a,?_⟩
  intro b
  by_cases e : b = zero
  · subst b
    exact ⟨zero,fun _ => .inr (self_s _)⟩
  obtain ⟨t,m⟩ : ∃ t, t ∈ᵥ b := by
    apply Classical.byContradiction
    intro k
    exact e (Frame.ext _ _ fun u => ⟨fun u' => (k ⟨u,u'⟩).elim,fun z => (empty u z).elim⟩)
  by_cases hit : ∃ c, c ∈ᵥ b ∧ a ≠ c
  · obtain ⟨c,hc,ac⟩ := hit
    exact ⟨c,fun _ => .inl ⟨hc,.inl ac⟩⟩
  refine ⟨t,fun d => .inl ⟨m,.inr ?_⟩⟩
  by_cases db : d ∈ᵥ b
  · right
    have ad : a = d := Classical.byContradiction fun z => hit ⟨d,db,z⟩
    rw [←ad]
    exact fun xa => nz (n+1) (smem.mp xa)
  · exact .inl db

theorem T428 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ b ∧ (¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ b) ∨ ¬(x = c))) ∨ a = b)) := by
  apply pos
  intro n
  refine ⟨zero,?_⟩
  intro b
  by_cases e : b = zero
  · exact ⟨zero,fun _ => .inr e.symm⟩
  obtain ⟨c,cb,v⟩ := safeLast (num (n+3)) b e
  refine ⟨c,fun d => .inl ⟨cb,?_⟩⟩
  by_cases db : d ∈ᵥ b
  · by_cases u : (num (n+3) : S) = c
    · exact .inl (v d db u).2
    · exact .inr (.inr u)
  · exact .inr (.inl db)

theorem T429 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ b ∧ (¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ c))) ∨ a = b)) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨b,ne,_,up⟩ := ladderAway (num (n+3)) a
  obtain ⟨c,v⟩ := h b
  obtain ⟨cb,z⟩ := (v (succ c)).resolve_right ne.symm
  obtain ⟨xc,sc⟩ := up c cb
  exact z.elim (fun t => t (step _)) (fun t => t.elim (fun j => j sc) (fun j => j xc))

theorem T430 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ b ∧ (¬(c ∈ᵥ d) ∨ ¬(d ∈ᵥ b) ∨ ¬(x ∈ᵥ c))) ∨ b ∈ᵥ a)) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨b,_,na,up⟩ := ladderAway (num (n+3)) a
  obtain ⟨c,v⟩ := h b
  obtain ⟨cb,z⟩ := (v (succ c)).resolve_right na
  obtain ⟨xc,sc⟩ := up c cb
  exact z.elim (fun t => t (step _)) (fun t => t.elim (fun j => j sc) (fun j => j xc))

theorem T431 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∀ d, ((c ∈ᵥ b ∧ (¬(d ∈ᵥ b) ∨ ¬(x = c) ∨ ¬(x ∈ᵥ d))) ∨ a = b)) := by
  apply pos
  intro n
  refine ⟨zero,?_⟩
  intro b
  by_cases e : b = zero
  · exact ⟨zero,fun _ => .inr e.symm⟩
  obtain ⟨c,cb,v⟩ := safeLast (num (n+3)) b e
  refine ⟨c,fun d => .inl ⟨cb,?_⟩⟩
  by_cases db : d ∈ᵥ b
  · by_cases u : (num (n+3) : S) = c
    · exact .inr (.inr (v d db u).1)
    · exact .inr (.inl u)
  · exact .inl db

theorem T432 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (a ∈ᵥ c ∧ d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x = c) ∨ ¬(b ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨_,_,_,u,_⟩ := h zero
  have rise (b) (ba : b ∈ᵥ a) : a ∈ᵥ num (n+3) ∧ ∃ d, d ∈ᵥ a ∧ b ∈ᵥ d := by
    obtain ⟨c,d,ac,da,v⟩ := h b
    obtain ⟨bd,rfl⟩ := v.resolve_right fun z => z ba
    exact ⟨ac,d,da,bd⟩
  exact liftMember _ (rise _ u).1 ⟨_,u⟩ (fun b ba => (rise b ba).2)

theorem T433 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (b ∈ᵥ c ∧ d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ x = c) ∨ ¬(b ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨_,_,_,u,_⟩ := h zero
  refine noRise (n+3) ⟨_,u⟩ ?_
  intro b ba
  obtain ⟨c,d,bc,da,v⟩ := h b
  obtain ⟨bd,rfl⟩ := v.resolve_right fun z => z ba
  exact ⟨bc,d,da,bd⟩

theorem T434 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ c ∈ᵥ d ∧ ((b ∈ᵥ c ∧ x = d) ∨ ¬(b ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨_,_,u,_⟩ := h zero
  refine noRise (n+3) ⟨_,u⟩ ?_
  intro b ba
  obtain ⟨c,d,ca,cd,v⟩ := h b
  obtain ⟨bc,rfl⟩ := v.resolve_right fun z => z ba
  exact ⟨transitive _ bc cd,c,ca,bc⟩

theorem T435 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ x ∈ᵥ d ∧ (¬(b ∈ᵥ a) ∨ b = d))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,b,nextL ba,step _,inL ba,.inr rfl⟩
  · exact ⟨succ (sing x),sing x,nextL (seedL _),step _,self_s _,.inl ba⟩

theorem T436 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((b = d ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,b,nextL ba,step _,.inl ⟨rfl,inL ba⟩⟩
  · exact ⟨sing x,x,seedL _,self_s _,.inr ba⟩

theorem T437 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((b = d ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,b,nextL ba,step _,.inl ⟨rfl,inL ba⟩⟩
  · exact ⟨sing x,x,seedL _,self_s _,.inr ba⟩

theorem T438 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ c ∧ ((b ∈ᵥ c ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,b,nextL ba,step _,.inl ⟨step _,inL ba⟩⟩
  · exact ⟨sing x,x,seedL _,self_s _,.inr ba⟩

theorem T439 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ d ∈ᵥ x ∧ ((b ∈ᵥ c ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,zero,nextL ba,mem0 _,.inl ⟨step _,inL ba⟩⟩
  · exact ⟨sing x,zero,seedL _,mem0 _,.inr ba⟩

theorem T440 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ x ∈ᵥ c ∧ ((b ∈ᵥ c ∧ d ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,x,nextL ba,inL (nextL ba),.inl ⟨step _,inL ba⟩⟩
  · exact ⟨sing x,x,seedL _,self_s _,.inr ba⟩

theorem T441 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ x ∈ᵥ d ∧ ((b = d ∧ b ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,b,nextL ba,inL ba,.inl ⟨rfl,step _⟩⟩
  · exact ⟨sing x,sing x,seedL _,self_s _,.inr ba⟩

theorem T442 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ x ∈ᵥ d ∧ ((b = d ∧ d ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,b,nextL ba,inL ba,.inl ⟨rfl,step _⟩⟩
  · exact ⟨sing x,sing x,seedL _,self_s _,.inr ba⟩

theorem T443 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ x ∈ᵥ d ∧ ((b ∈ᵥ c ∧ d ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let t := sing x
  refine ⟨ladder t,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder t
  · exact ⟨succ b,t,nextL ba,self_s _,.inl ⟨step _,inL ba⟩⟩
  · exact ⟨sing t,t,seedL _,self_s _,.inr ba⟩

theorem T444 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((a ∈ᵥ d ∧ b ∈ᵥ c ∧ x = d) ∨ ¬(b ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨t,_,ta,_⟩ := h zero
  have rise (b) (ba : b ∈ᵥ a) : a ∈ᵥ num (n+3) ∧ ∃ c, c ∈ᵥ a ∧ b ∈ᵥ c := by
    obtain ⟨c,d,ca,v⟩ := h b
    obtain ⟨ad,bc,rfl⟩ := v.resolve_right fun z => z ba
    exact ⟨ad,c,ca,bc⟩
  exact liftMember _ (rise _ ta).1 ⟨t,ta⟩ (fun b ba => (rise b ba).2)

theorem T445 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b = d ∧ b ∈ᵥ c ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,b,nextL ba,.inl ⟨rfl,step _,inL ba⟩⟩
  · exact ⟨sing x,x,seedL _,.inr ba⟩

theorem T446 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b = d ∧ d ∈ᵥ c ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,b,nextL ba,.inl ⟨rfl,step _,inL ba⟩⟩
  · exact ⟨sing x,x,seedL _,.inr ba⟩

theorem T447 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b = d ∧ d ∈ᵥ c ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,b,nextL ba,.inl ⟨rfl,step _,inL ba⟩⟩
  · exact ⟨sing x,x,seedL _,.inr ba⟩

theorem T448 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ b ∈ᵥ d ∧ x = d) ∨ ¬(b ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨t,_,ta,_⟩ := h zero
  refine noRise (n+3) ⟨_,ta⟩ ?_
  intro b ba
  obtain ⟨c,d,ca,v⟩ := h b
  obtain ⟨bc,m,rfl⟩ := v.resolve_right fun z => z ba
  exact ⟨m,c,ca,bc⟩

theorem T449 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d ∧ x = d) ∨ ¬(b ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,h⟩
  obtain ⟨t,_,ta,_⟩ := h zero
  refine noRise (n+3) ⟨_,ta⟩ ?_
  intro b ba
  obtain ⟨c,d,ca,v⟩ := h b
  obtain ⟨bc,m,rfl⟩ := v.resolve_right fun z => z ba
  exact ⟨transitive _ bc m,c,ca,bc⟩

theorem T450 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ b ∧ x = d) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,x,nextL ba,.inl ⟨step _,inL ba,rfl⟩⟩
  · exact ⟨_,zero,seedL _,.inr ba⟩

theorem T451 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ b ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,x,nextL ba,.inl ⟨step _,inL ba,inL ba⟩⟩
  · exact ⟨_,zero,seedL _,.inr ba⟩

theorem T452 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ b ∧ x ∈ᵥ c) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,x,nextL ba,.inl ⟨step _,inL ba,inL (nextL ba)⟩⟩
  · exact ⟨_,zero,seedL _,.inr ba⟩

theorem T453 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ b ∧ x ∈ᵥ d) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder (sing x),?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder (sing x)
  · exact ⟨succ b,sing x,nextL ba,.inl ⟨step _,inL ba,self_s _⟩⟩
  · exact ⟨_,zero,seedL _,.inr ba⟩

theorem T454 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ c ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,b,nextL ba,.inl ⟨step _,step _,inL ba⟩⟩
  · exact ⟨_,zero,seedL _,.inr ba⟩

theorem T455 : Larger (fun x : S => ∃ a, ∀ b, ∃ c, ∃ d, (c ∈ᵥ a ∧ ((b ∈ᵥ c ∧ d ∈ᵥ x ∧ x ∈ᵥ b) ∨ ¬(b ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,?_⟩
  intro b
  by_cases ba : b ∈ᵥ ladder x
  · exact ⟨succ b,zero,nextL ba,.inl ⟨step _,mem0 _,inL ba⟩⟩
  · exact ⟨_,zero,seedL _,.inr ba⟩

theorem T456 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (a = b ∧ d ∈ᵥ a ∧ ((c ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ b)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,ladder x,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,rfl,nextL h,.inl ⟨step _,inL h⟩⟩
  · exact ⟨_,rfl,seedL _,.inr h⟩

theorem T457 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (a ∈ᵥ b ∧ d ∈ᵥ a ∧ x = b ∧ (¬(c ∈ᵥ a) ∨ c ∈ᵥ d))) := by
  apply neg
  rintro n ⟨a,b,h⟩
  obtain ⟨t,ab,ta,rfl,_⟩ := h zero
  refine liftMember (n+3) ab ⟨_,ta⟩ ?_
  intro c ca
  obtain ⟨d,_,da,_,v⟩ := h c
  exact ⟨d,da,v.resolve_left (fun z => z ca)⟩

theorem T458 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (a ∈ᵥ b ∧ d ∈ᵥ a ∧ ((c ∈ᵥ d ∧ x = b) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,b,h⟩
  obtain ⟨t,ab,ta,_⟩ := h zero
  obtain ⟨_,_,_,v⟩ := h t
  have e := (v.resolve_right (fun u => u ta)).2
  subst b
  refine liftMember (n+3) ab ⟨_,ta⟩ ?_
  intro c ca
  obtain ⟨d,_,da,z⟩ := h c
  exact ⟨d,da,(z.resolve_right (fun u => u ca)).1⟩

theorem T459 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (a ∈ᵥ d ∧ d ∈ᵥ b ∧ ((c ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ b)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨x,ladder x,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,inL (nextL h),nextL h,.inl ⟨step _,inL h⟩⟩
  · exact ⟨_,self_s x,seedL _,.inr h⟩

theorem T460 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (a ∈ᵥ x ∧ d ∈ᵥ b ∧ ((c ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ b)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨zero,ladder x,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,mem0 _,nextL h,.inl ⟨step _,inL h⟩⟩
  · exact ⟨_,mem0 _,seedL _,.inr h⟩

theorem T461 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ d ∈ᵥ b ∧ x = a ∧ (¬(c ∈ᵥ b) ∨ c ∈ᵥ d))) := by
  apply neg
  rintro n ⟨a,b,h⟩
  obtain ⟨t,_,tb,rfl,_⟩ := h zero
  refine noRise (n+3) ⟨_,tb⟩ ?_
  intro c cb
  obtain ⟨d,dx,db,_,v⟩ := h c
  have cd := v.resolve_left (fun e => e cb)
  exact ⟨transitive _ cd dx,d,db,cd⟩

theorem T462 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ d ∈ᵥ b ∧ ((c ∈ᵥ d ∧ x = a) ∨ ¬(c ∈ᵥ b)))) := by
  apply neg
  rintro n ⟨a,b,h⟩
  obtain ⟨t,_,tb,_⟩ := h zero
  refine noRise (n+3) ⟨_,tb⟩ ?_
  intro c cb
  obtain ⟨d,da,db,v⟩ := h c
  obtain ⟨cd,rfl⟩ := v.resolve_right (fun e => e cb)
  exact ⟨transitive _ cd da,d,db,cd⟩

theorem T463 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ d ∈ᵥ b ∧ ((c ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,ladder x,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,nextL h,nextL h,.inl ⟨step _,inL h⟩⟩
  · exact ⟨_,seedL _,seedL _,.inr h⟩

theorem T464 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x = b ∧ ((a ∈ᵥ b ∧ c ∈ᵥ d) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,b,h⟩
  obtain ⟨t,ta,rfl,_⟩ := h zero
  obtain ⟨_,_,_,u⟩ := h t
  have ax := (u.resolve_right fun z => z ta).1
  refine liftMember _ ax ⟨t,ta⟩ ?_
  intro c ca
  obtain ⟨d,da,_,v⟩ := h c
  exact ⟨d,da,(v.resolve_right fun z => z ca).2⟩

theorem T465 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x = b ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,x,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,nextL h,rfl,.inl ⟨inL h,step _⟩⟩
  · exact ⟨_,seedL _,rfl,.inr h⟩

theorem T466 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x = b ∧ ((c ∈ᵥ b ∧ c ∈ᵥ d) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,b,h⟩
  obtain ⟨t,ta,rfl,_⟩ := h zero
  refine noRise (n+3) ⟨t,ta⟩ ?_
  intro c ca
  obtain ⟨d,da,_,v⟩ := h c
  obtain ⟨cx,cd⟩ := v.resolve_right fun z => z ca
  exact ⟨cx,d,da,cd⟩

theorem T467 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x = b ∧ ((c ∈ᵥ d ∧ d ∈ᵥ b) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,b,h⟩
  obtain ⟨t,ta,rfl,_⟩ := h zero
  refine noRise (n+3) ⟨t,ta⟩ ?_
  intro c ca
  obtain ⟨d,da,_,v⟩ := h c
  obtain ⟨cd,dx⟩ := v.resolve_right fun z => z ca
  exact ⟨transitive _ cd dx,d,da,cd⟩

theorem T468 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ b ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let b := sing x
  refine ⟨ladder b,b,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder b
  · exact ⟨succ c,nextL h,self_s _,.inl ⟨inL h,step _⟩⟩
  · exact ⟨_,seedL _,self_s _,.inr h⟩

theorem T469 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ x ∈ᵥ d ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,x,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,nextL h,inL (nextL h),.inl ⟨inL h,step _⟩⟩
  · exact ⟨_,seedL _,self_s _,.inr h⟩

theorem T470 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((a ∈ᵥ b ∧ c ∈ᵥ d ∧ x = b) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,b,h⟩
  obtain ⟨t,ta,_⟩ := h zero
  obtain ⟨_,_,u⟩ := h t
  obtain ⟨ab,_,rfl⟩ := u.resolve_right fun z => z ta
  refine liftMember (n+3) ab ⟨t,ta⟩ ?_
  intro c ca
  obtain ⟨d,da,v⟩ := h c
  exact ⟨d,da,(v.resolve_right fun z => z ca).2.1⟩

theorem T471 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d ∧ x = b) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let b := x
  refine ⟨ladder x,b,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,nextL h,.inl ⟨inL h,step _,rfl⟩⟩
  · exact ⟨_,seedL _,.inr h⟩

theorem T472 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d ∧ x ∈ᵥ b) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let b := sing x
  refine ⟨ladder b,b,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder b
  · exact ⟨succ c,nextL h,.inl ⟨inL h,step _,self_s _⟩⟩
  · exact ⟨_,seedL _,.inr h⟩

theorem T473 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let b := x
  refine ⟨ladder x,b,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,nextL h,.inl ⟨inL h,step _,inL h⟩⟩
  · exact ⟨_,seedL _,.inr h⟩

theorem T474 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ c ∧ c ∈ᵥ d ∧ x ∈ᵥ d) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let b := x
  refine ⟨ladder x,b,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,nextL h,.inl ⟨inL h,step _,inL (nextL h)⟩⟩
  · exact ⟨_,seedL _,.inr h⟩

theorem T475 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ d ∧ c ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let b := x
  refine ⟨ladder x,b,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,nextL h,.inl ⟨inL (nextL h),step _,inL h⟩⟩
  · exact ⟨_,seedL _,.inr h⟩

theorem T476 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((b ∈ᵥ x ∧ c ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  let b := (zero : S)
  refine ⟨ladder x,b,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,nextL h,.inl ⟨mem0 _,step _,inL h⟩⟩
  · exact ⟨_,seedL _,.inr h⟩

theorem T477 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((c ∈ᵥ b ∧ c ∈ᵥ d ∧ x = b) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,b,h⟩
  obtain ⟨t,ta,_⟩ := h zero
  refine noRise (n+3) ⟨t,ta⟩ ?_
  intro c ca
  obtain ⟨d,da,v⟩ := h c
  obtain ⟨cb,cd,rfl⟩ := v.resolve_right fun z => z ca
  exact ⟨cb,d,da,cd⟩

theorem T478 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((c ∈ᵥ b ∧ c ∈ᵥ d ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,ladder x,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,nextL h,.inl ⟨h,step _,inL h⟩⟩
  · exact ⟨_,seedL _,.inr h⟩

theorem T479 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((c ∈ᵥ d ∧ d ∈ᵥ b ∧ x = b) ∨ ¬(c ∈ᵥ a)))) := by
  apply neg
  rintro n ⟨a,b,h⟩
  obtain ⟨t,ta,_⟩ := h zero
  refine noRise (n+3) ⟨t,ta⟩ ?_
  intro c ca
  obtain ⟨d,da,v⟩ := h c
  obtain ⟨cd,db,rfl⟩ := v.resolve_right fun z => z ca
  exact ⟨transitive _ cd db,d,da,cd⟩

theorem T480 : Larger (fun x : S => ∃ a, ∃ b, ∀ c, ∃ d, (d ∈ᵥ a ∧ ((c ∈ᵥ d ∧ d ∈ᵥ b ∧ x ∈ᵥ c) ∨ ¬(c ∈ᵥ a)))) := by
  apply pos
  intro n
  let x : S := num (n+3)
  refine ⟨ladder x,ladder x,?_⟩
  intro c
  by_cases h : c ∈ᵥ ladder x
  · exact ⟨succ c,nextL h,.inl ⟨step _,nextL h,inL h⟩⟩
  · exact ⟨_,seedL _,.inr h⟩

end Rayo55.Boundary
