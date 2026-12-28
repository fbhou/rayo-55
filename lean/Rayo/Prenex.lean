import Rayo.Prefix

namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]

namespace Form
@[simp] theorem q_rename (p : Form) (f : Nat → Nat) : (p.rename f).q = p.q := by
  induction p generalizing f <;> simp [rename, q, *]

def join (n m : Nat) (p t : Form) :=
  conj (p.rename (· + m)) (t.rename (lifts m (· + n)))

theorem join_eval (a b : List Bool) (p t : Form) (ρ : Env S) :
    run (a ++ b) (fun σ => (join a.length b.length p t).eval σ) ρ ↔
      run a (fun σ => p.eval σ) ρ ∧ run b (fun σ => t.eval σ) ρ := by
  simp only [join,eval, eval_rename]
  exact run_pair a b (fun σ => p.eval σ) (fun σ => t.eval σ) ρ

theorem join_within {p t : Form} {n i j : Nat}
    (hp : p.within (n+i)) (ht : t.within (n+j)) :
    (join i j p t).within (n+(i+j)) := by
  constructor
  · exact within_rename hp (by intro v hv; omega)
  · exact within_rename ht (by intro v hv; simp only [lifts]; split <;> omega)
end Form

/-- Both orders of independent quantifier groups are admissible. -/
inductive Front : Form → List Bool → Form → Prop where
  | atom (a : Atom) : Front (.atom a) [] (.atom a)
  | neg {p a t} : Front p a t → Front (.neg p) (a.map (!·)) (.neg t)
  | ex {p a t} : Front p a t → Front (.ex p) (true::a) t
  | conj {p q a b t u} : Front p a t → Front q b u →
      Front (.conj p q) (a ++ b) (Form.join a.length b.length t u)
  | swap {p q a b t u} : Front p a t → Front q b u →
      Front (.conj p q) (b ++ a) (Form.join b.length a.length u t)

namespace Front
variable {p t : Form} {bs : List Bool}

theorem exists_front (p : Form) : ∃ bs t, Front p bs t := by
  induction p with
  | atom a => exact ⟨_,_,.atom a⟩
  | neg p ih => obtain ⟨_,_,h⟩ := ih; exact ⟨_,_,.neg h⟩
  | ex p ih => obtain ⟨_,_,h⟩ := ih; exact ⟨_,_,.ex h⟩
  | conj p q ip iq =>
    obtain ⟨_,_,hp⟩ := ip
    obtain ⟨_,_,hq⟩ := iq
    exact ⟨_,_,.conj hp hq⟩

theorem spec (h : Front p bs t) : bs.length = p.q ∧ t.q = 0 ∧
    t.len + 4 * p.q = p.len ∧ (∀ n, p.within n → t.within (n+bs.length)) := by
  induction h with
  | atom a => exact ⟨rfl,rfl,rfl,fun _ h => h⟩
  | neg h ih =>
    obtain ⟨e,g,c,s⟩ := ih
    simp only [List.length_map,Form.q,Form.len,Form.within]
    exact ⟨e,g,by omega,s⟩
  | ex h ih =>
    obtain ⟨e,g,c,s⟩ := ih
    simp only [List.length_cons,Form.q,Form.len,Form.within]
    refine ⟨by omega,g,by omega,fun n hw => ?_⟩
    simpa only [Nat.add_assoc,Nat.add_comm 1] using s (n+1) hw
  | conj _ _ ip iq =>
    obtain ⟨ep,gp,cp,sp⟩ := ip
    obtain ⟨eq,gq,cq,sq⟩ := iq
    simp only [List.length_append, Form.join, Form.q, Form.q_rename, Form.len, Form.len_rename]
    exact ⟨by omega,by omega,by omega,fun n hw => Form.join_within (sp n hw.1) (sq n hw.2)⟩
  | swap _ _ ip iq =>
    obtain ⟨ep,gp,cp,sp⟩ := ip
    obtain ⟨eq,gq,cq,sq⟩ := iq
    simp only [List.length_append, Form.join, Form.q, Form.q_rename, Form.len, Form.len_rename]
    exact ⟨by omega,by omega,by omega,fun n hw => Form.join_within (sq n hw.2) (sp n hw.1)⟩

theorem sem (h : Front p bs t) (ρ : Env S) :
    p.eval ρ ↔ run bs (fun σ => t.eval σ) ρ := by
  induction h generalizing ρ with
  | atom a => exact Iff.rfl
  | neg h ih => exact (not_congr (ih ρ)).trans (run_neg _ _ ρ).symm
  | ex h ih => exact exists_congr fun x => ih (push x ρ)
  | conj _ _ ip iq => exact (and_congr (ip ρ) (iq ρ)).trans (Form.join_eval _ _ _ _ ρ).symm
  | swap _ _ ip iq =>
    exact (and_congr (ip ρ) (iq ρ)).trans (and_comm.trans (Form.join_eval _ _ _ _ ρ).symm)
end Front

def Same (x y x' y' : S) := (x = y ↔ x' = y') ∧ (mem x y ↔ mem x' y') ∧ (mem y x ↔ mem y' x')
def SameEnv (ρ σ : Env S) := ∀ i j, Same (ρ i) (ρ j) (σ i) (σ j)

theorem Same.diag (x y : S) : Same x x y y :=
  ⟨iff_of_true rfl rfl,iff_of_false (ir x) (ir y),iff_of_false (ir x) (ir y)⟩

theorem Same.flip {a b c d : S} (h : Same a b c d) : Same b a d c :=
  ⟨eq_comm.trans (h.1.trans eq_comm),h.2.2,h.2.1⟩

theorem Same.symm {a b c d : S} (h : Same a b c d) : Same c d a b :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

theorem SameEnv.push {ρ σ : Env S} {x y : S} (h : SameEnv ρ σ)
    (h' : ∀ i, Same (ρ i) x (σ i) y) : SameEnv (Rayo.push x ρ) (Rayo.push y σ) := by
  intro i j
  cases i <;> cases j
  · exact Same.diag _ _
  · exact (h' _).flip
  · exact h' _
  · exact h _ _

theorem Form.qfree {p : Form} {ρ σ : Env S} (hq : p.q = 0) (h : SameEnv ρ σ) :
    p.eval ρ ↔ p.eval σ := by
  induction p with
  | atom a =>
    simp only [eval,Atom.eval]
    split
    · exact (h _ _).1
    · exact (h _ _).2.1
  | neg p ih => exact not_congr (ih hq)
  | conj p q ip iq =>
    simp only [Form.q] at hq
    exact and_congr (ip (by omega)) (iq (by omega))
  | ex p ih => simp [q] at hq

def Game (R : Env S → Env S → Prop) : List Bool → Env S → Env S → Prop
  | [], ρ, σ => R ρ σ
  | b::bs, ρ, σ =>
    if b then ∀ x, ∃ y, Game R bs (push x ρ) (push y σ)
    else ∀ y, ∃ x, Game R bs (push x ρ) (push y σ)

omit [Frame S] in
theorem Game.play {R : Env S → Env S → Prop} {bs} {ρ σ} {P Q : Env S → Prop}
    (h : Game R bs ρ σ) (v : ∀ r s, R r s → P r → Q s) :
    run bs P ρ → run bs Q σ := by
  induction bs generalizing ρ σ with
  | nil => exact v ρ σ h
  | cons b bs ih =>
    cases b
    · intro hp y
      obtain ⟨x,hr⟩ := h y
      exact ih hr (hp x)
    · rintro ⟨x,hx⟩
      obtain ⟨y,hr⟩ := h x
      exact ⟨y,ih hr hx⟩

theorem Front.transfer {p t : Form} {bs} {x y : S}
    (h : Front p bs t) (g : Game SameEnv bs (fun _ => x) (fun _ => y)) :
    p.holds x → p.holds y :=
  fun hp => (h.sem _).mpr (g.play (P := fun ρ => t.eval ρ)
    (fun _ _ he => (Form.qfree h.spec.2.1 he).mp) ((h.sem _).mp hp))

theorem Front.exclude {p t : Form} {bs} (h : Front p bs t)
    (g : ∀ n, ∃ y : S, num (n+2) ≠ y ∧ Game SameEnv bs (fun _ => num (n+2)) (fun _ => y)) :
    Avoids (S := S) p.holds := by
  intro n hu
  obtain ⟨y,hne,hg⟩ := g n
  exact hne (hu.2 y (h.transfer hg hu.1)).symm

variable [Images S]

theorem game_up {bs : List Bool} (h : ∀ b ∈ bs, b = true) (ρ : Env S) :
    Game SameEnv bs ρ (bump ∘ ρ) := by
  induction bs generalizing ρ with
  | nil =>
    intro i j
    exact ⟨⟨congrArg bump,bump_inj⟩,bump_mem.symm,bump_mem.symm⟩
  | cons b bs ih =>
    have hb := h b (by simp)
    subst b
    intro x
    refine ⟨bump x,?_⟩
    have e : push (bump x) (bump ∘ ρ) = bump ∘ (push x ρ) := by
      funext i
      cases i <;> rfl
    rw [e]
    exact ih (fun b hb => h b (by simp [hb])) _

theorem game_down {bs : List Bool} (h : ∀ b ∈ bs, b = false) (ρ : Env S) :
    Game SameEnv bs (bump ∘ ρ) ρ := by
  induction bs generalizing ρ with
  | nil =>
    intro i j
    exact ⟨⟨bump_inj,congrArg bump⟩,bump_mem,bump_mem⟩
  | cons b bs ih =>
    have hb := h b (by simp)
    subst b
    intro x
    refine ⟨bump x,?_⟩
    have e : push (bump x) (bump ∘ ρ) = bump ∘ (push x ρ) := by
      funext i
      cases i <;> rfl
    rw [e]
    exact ih (fun b hb => h b (by simp [hb])) _

theorem Front.all_ex {p t : Form} {bs} (h : Front p bs t) (e : ∀ b ∈ bs, b = true) :
    Avoids (S := S) p.holds := by
  apply h.exclude
  intro n
  refine ⟨num (n+2+1),ne_of_mem (step _),?_⟩
  have hu := game_up e (fun _ => num (n+2) : Env S)
  simpa only [Function.comp_def,bump_num] using hu

theorem Front.all_all {p t : Form} {bs} (h : Front p bs t) (e : ∀ b ∈ bs, b = false) :
    Avoids (S := S) p.holds := by
  apply h.exclude
  intro n
  refine ⟨num (n+1), (ne_of_mem (step _)).symm,?_⟩
  have hu := game_down e (fun _ => num (n+1) : Env S)
  simpa only [Function.comp_def,bump_num] using hu

end Rayo
