import Manual

/-! Original four constructors. De Bruijn index 0 refers to the most recent
binder, or to the input in a one-variable context. Negative connectives
and quantifiers are charged independently, including consecutive ones. -/
namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S T : Type u}

abbrev Env (S : Type u) := Nat → S

def push (a : S) (ρ : Env S) : Env S
  | 0 => a
  | i+1 => ρ i

@[simp] theorem push_zero (a : S) (ρ : Env S) : push a ρ 0 = a := rfl
@[simp] theorem push_succ (a : S) (ρ : Env S) (i) : push a ρ (i+1) = ρ i := rfl

structure Atom where
  l : Nat
  r : Nat
  eq : Bool
  deriving DecidableEq, Repr

namespace Atom
def within (n : Nat) (a : Atom) := a.l < n ∧ a.r < n

def rename (a : Atom) (f : Nat → Nat) : Atom := ⟨f a.l, f a.r, a.eq⟩

def eval [Frame S] (a : Atom) (ρ : Env S) : Prop :=
  if a.eq then ρ a.l = ρ a.r else mem (ρ a.l) (ρ a.r)

@[simp] theorem eval_rename [Frame S] (a : Atom) (f : Nat → Nat) (ρ : Env S) :
    (a.rename f).eval ρ ↔ a.eval (ρ ∘ f) := Iff.rfl

theorem eval_congr [Frame S] {a : Atom} {ρ σ : Env S}
    (hl : ρ a.l = σ a.l) (hr : ρ a.r = σ a.r) :
    a.eval ρ ↔ a.eval σ := by simp [eval, hl, hr]

end Atom

inductive Form where
  | atom : Atom → Form
  | neg : Form → Form
  | conj : Form → Form → Form
  | ex : Form → Form
  deriving Repr, DecidableEq

namespace Form

def within (n : Nat) : Form → Prop
  | atom a => a.within n
  | neg p => p.within n
  | conj p q => p.within n ∧ q.within n
  | ex p => p.within (n+1)

def len : Form → Nat
  | atom _ => 3
  | neg p => p.len + 3
  | conj p q => p.len + q.len + 3
  | ex p => p.len + 4

def k : Form → Nat
  | atom _ => 1
  | neg p | ex p => p.k
  | conj p q => p.k + q.k

def q : Form → Nat
  | atom _ => 0
  | neg p => p.q
  | ex p => p.q + 1
  | conj p t => p.q + t.q

def r : Form → Nat
  | atom _ => 0
  | neg p => p.r + 1
  | ex p => p.r
  | conj p t => p.r + t.r

theorem cost (p : Form) : p.len + 3 = 6 * p.k + 4 * p.q + 3 * p.r := by
  induction p <;> simp only [len,k,q,r] <;> omega

theorem k_pos (p : Form) : 0 < p.k := by
  induction p <;> simp only [k] <;> omega

theorem min_len (p : Form) : 3 ≤ p.len := by
  have := cost p
  have := k_pos p
  omega

def eval [Frame S] (ρ : Env S) : Form → Prop
  | atom a => a.eval ρ
  | neg p => ¬ p.eval ρ
  | conj p t => p.eval ρ ∧ t.eval ρ
  | ex p => ∃ a, p.eval (push a ρ)

def holds [Frame S] (p : Form) (x : S) := p.eval (fun _ => x)

theorem eval_congr [Frame S] {p : Form} {n : Nat} {ρ σ : Env S}
    (hp : p.within n) (h : ∀ i, i < n → ρ i = σ i) :
    p.eval ρ ↔ p.eval σ := by
  induction p generalizing n ρ σ with
  | atom a => exact Atom.eval_congr (h _ hp.1) (h _ hp.2)
  | neg p ih => exact not_congr (ih hp h)
  | conj p t ip it => exact and_congr (ip hp.1 h) (it hp.2 h)
  | ex p ih =>
    apply exists_congr
    intro a
    apply ih (n := n+1) hp
    intro i hi
    cases i with
    | zero => rfl
    | succ j => exact h _ (Nat.lt_of_succ_lt_succ hi)

def lift (f : Nat → Nat) : Nat → Nat := push 0 (Nat.succ ∘ f)

def rename (f : Nat → Nat) : Form → Form
  | atom a => atom (a.rename f)
  | neg p => neg (p.rename f)
  | conj p t => conj (p.rename f) (t.rename f)
  | ex p => ex (p.rename (lift f))

@[simp] theorem len_rename (p : Form) (f : Nat → Nat) : (p.rename f).len = p.len := by
  induction p generalizing f <;> simp [rename,len, *]

theorem within_rename {p : Form} {n m : Nat} {f : Nat → Nat} (hp : p.within n)
    (h : ∀ i, i < n → f i < m) : (p.rename f).within m := by
  induction p generalizing n m f with
  | atom a => exact ⟨h _ hp.1, h _ hp.2⟩
  | neg p ih => exact ih hp h
  | conj p t ip it => exact ⟨ip hp.1 h, it hp.2 h⟩
  | ex p ih =>
    apply ih (n := n+1) (m := m+1) (f := lift f) hp
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (h j (Nat.lt_of_succ_lt_succ hi))

theorem eval_rename [Frame S] (p : Form) (f : Nat → Nat) (ρ : Env S) :
    (p.rename f).eval ρ ↔ p.eval (ρ ∘ f) := by
  induction p generalizing ρ f with
  | atom a => exact Iff.rfl
  | neg p ih => exact not_congr (ih _ _)
  | conj p t ip it => exact and_congr (ip _ _) (it _ _)
  | ex p ih =>
    apply exists_congr
    intro a
    have e : push a ρ ∘ lift f = push a (ρ ∘ f) := by
      funext i
      cases i <;> rfl
    exact (ih (lift f) (push a ρ)).trans (by rw [e])

def two : Form :=
  .neg (.ex (.neg (.conj
    (.ex (.conj (.atom ⟨0,2,false⟩) (.neg (.atom ⟨1,0,true⟩))))
    (.neg (.conj (.ex (.atom ⟨0,1,false⟩))
      (.ex (.conj (.atom ⟨0,2,false⟩) (.atom ⟨1,0,false⟩))))))))

def one : Form :=
  .conj (.ex (.atom ⟨0,1,false⟩))
        (.neg (.ex (.ex (.conj (.atom ⟨0,1,false⟩) (.atom ⟨1,2,false⟩)))))

theorem two_len : two.len = 55 := rfl
theorem one_len : one.len = 30 := rfl
theorem two_scoped : two.within 1 := by simp [two,within,Atom.within]
theorem one_scoped : one.within 1 := by simp [one,within,Atom.within]
theorem two_unique [Frame S] : UniqueAt two.holds (num 2 : S) := literal_upper

theorem one_unique [Frame S] : UniqueAt one.holds (num 1 : S) := by
  change UniqueAt (fun x : S => (∃ a, mem a x) ∧ ¬∃ a b, mem b a ∧ mem a x) (sing zero)
  constructor
  · refine ⟨⟨_,self_s _⟩, ?_⟩
    rintro ⟨a,b,hba,ha⟩
    exact empty b (smem.mp ha ▸ hba)
  · rintro x ⟨⟨a,ha⟩,h⟩
    have all : ∀ b, mem b x → b = zero := by
      intro b hb
      exact Frame.ext _ _ (fun c => ⟨fun hc => (h ⟨b,c,hc,hb⟩).elim,
        fun hc => (empty c hc).elim⟩)
    apply Frame.ext
    intro b
    rw [smem]
    exact ⟨all b, fun e => (e.trans (all a ha).symm).symm ▸ ha⟩

end Form

def Named (S : Type u) [Frame S] (budget m : Nat) : Prop :=
  ∃ p : Form, p.within 1 ∧ p.len ≤ budget ∧ UniqueAt p.holds (num m : S)

theorem two_named (S : Type u) [Frame S] {n} (h : 55 ≤ n) : Named S n 2 :=
  ⟨_, Form.two_scoped, h, Form.two_unique⟩

theorem one_named (S : Type u) [Frame S] {n} (h : 30 ≤ n) : Named S n 1 :=
  ⟨_, Form.one_scoped, h, Form.one_unique⟩

def Lower (S : Type u) [Frame S] (n : Nat) :=
  ∀ p : Form, p.within 1 → p.len ≤ n → Avoids (S := S) p.holds

end Rayo
