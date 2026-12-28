import Rayo.Block

namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]

namespace Block

theorem body_rename (as : List Atom) (cs : List Block) (f) (ρ : Env S) :
    body (as.map (·.rename f)) (cs.map (·.rename f)) eval ρ ↔ body as cs eval (ρ ∘ f) := by
  simp only [body,List.forall_mem_map,Atom.eval_rename,eval_rename]

theorem body_append (as bs : List Atom) (cs ds : List Block) (ρ : Env S) :
    body (as ++ bs) (cs ++ ds) eval ρ ↔ body as cs eval ρ ∧ body bs ds eval ρ := by
  simp only [body,List.forall_mem_append]
  exact and_and_and_comm

def join : Block → Block → Block
  | mk k as cs, mk j bs ds =>
    let left := lifts k (· + j)
    let right := (· + k)
    mk (k+j) (as.map (·.rename left) ++ bs.map (·.rename right))
      (cs.map (·.rename left) ++ ds.map (·.rename right))

theorem scope_join {a b : Block} {n : Nat} (ha : a.scope n) (hb : b.scope n) :
    (a.join b).scope n := by
  cases a with | mk k as cs =>
  cases b with | mk j bs ds =>
  rw [scope] at ha hb
  have l : ∀ i, i < k+n → lifts k (· + j) i < k+j+n := by
    intro i hi
    simp only [lifts]
    split <;> omega
  have r : ∀ i, i < j+n → i+k < k+j+n := by omega
  simp only [join,scope,List.forall_mem_append,List.forall_mem_map]
  exact ⟨⟨fun a h => ⟨l _ (ha.1 a h).1,l _ (ha.1 a h).2⟩,
          fun b h => ⟨r _ (hb.1 b h).1,r _ (hb.1 b h).2⟩⟩,
         ⟨fun c h => scope_rename (ha.2 c h) l,fun d h => scope_rename (hb.2 d h) r⟩⟩

theorem weight_join (a b : Block) : (a.join b).weight = a.weight + b.weight := by
  cases a with | mk k as cs =>
  cases b with | mk j bs ds =>
  simp only [join,weight,List.length_append,List.length_map,List.map_append,List.sum_append,
    List.map_map,Function.comp_def,weight_rename]
  omega

theorem eval_join (a b : Block) (ρ : Env S) :
    (a.join b).eval ρ ↔ a.eval ρ ∧ b.eval ρ := by
  cases a with | mk k as cs =>
  cases b with | mk j bs ds =>
  simp only [join,eval_mk]
  apply Iff.trans _ (bind_pair k j _ _ _)
  apply bind_congr
  intro σ
  rw [body_append,body_rename,body_rename]
  rfl

def bindOne : Block → Block | mk k as cs => mk (k+1) as cs

theorem scope_bindOne {n} {a : Block} (h : a.scope (n+1)) : a.bindOne.scope n := by
  cases a with | mk k as cs =>
  simpa only [bindOne,scope,Nat.add_assoc,Nat.add_comm 1] using h

theorem weight_bindOne (a : Block) : a.bindOne.weight = a.weight + 4 := by
  cases a
  simp only [bindOne,weight]
  omega

theorem eval_bindOne (a : Block) (ρ : Env S) :
    a.bindOne.eval ρ ↔ ∃ x, a.eval (push x ρ) := by
  cases a
  simp only [bindOne,eval_mk,bind_succ]

theorem eval_not (a : Block) (ρ : Env S) :
    (mk 0 [] [a]).eval ρ ↔ ¬a.eval ρ := by simp [bind_zero,body]

theorem eval_atom (a : Atom) (ρ : Env S) :
    (mk 0 [a] []).eval ρ ↔ a.eval ρ := by simp [bind_zero,body]

end Block

namespace Form
def block : Form → Block
  | atom a => .mk 0 [a] []
  | neg p => .mk 0 [] [p.block]
  | conj p t => p.block.join t.block
  | ex p => p.block.bindOne

theorem block_scope {p : Form} {n} (h : p.within n) : p.block.scope n := by
  induction p generalizing n with
  | atom a => simpa [block,Block.scope] using (show a.within n from h)
  | neg p ih => simpa [block,Block.scope] using ih (n := n) h
  | conj p t ip it => exact Block.scope_join (ip h.1) (it h.2)
  | ex p ih => exact Block.scope_bindOne (ih h)

theorem block_cost (p : Form) : p.block.weight = p.len + 3 := by
  induction p <;> simp [block,Block.weight,Block.weight_join,Block.weight_bindOne,len, *] <;> omega

theorem block_eval (p : Form) (ρ : Env S) : p.block.eval ρ ↔ p.eval ρ := by
  induction p generalizing ρ with
  | atom a => exact Block.eval_atom a ρ
  | neg p ih => exact (Block.eval_not _ _).trans (not_congr (ih _))
  | conj p t ip it => exact (Block.eval_join _ _ _).trans (and_congr (ip _) (it _))
  | ex p ih => exact (Block.eval_bindOne _ _).trans (exists_congr fun x => ih _)

def bigAnd : List Form → Form
  | [] => atom ⟨0,0,true⟩
  | [p] => p
  | p::q::ps => conj p (bigAnd (q::ps))

theorem bigAnd_eval (ps : List Form) (ρ : Env S) :
    (bigAnd ps).eval ρ ↔ ∀ p ∈ ps, p.eval ρ := by
  induction ps with
  | nil => simp [bigAnd,eval,Atom.eval]
  | cons p ps ih =>
    cases ps with
    | nil => simp [bigAnd]
    | cons q ps =>
      rw [bigAnd,eval,ih]
      simp

theorem bigAnd_q (ps : List Form) : (bigAnd ps).q = (ps.map q).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [bigAnd]
    | cons q ps => rw [bigAnd,Form.q,ih];simp

def many : Nat → Form → Form
  | 0,p => p
  | k+1,p => ex (many k p)

theorem many_eval (k : Nat) (p : Form) (ρ : Env S) :
    (many k p).eval ρ ↔ bind k (fun σ => p.eval σ) ρ := by
  induction k generalizing ρ with
  | zero => exact (bind_zero (fun σ => p.eval σ) ρ).symm
  | succ k ih =>
    rw [many,eval,bind_succ]
    exact exists_congr fun _ => ih _

@[simp] theorem many_q (k : Nat) (p : Form) : (many k p).q = k + p.q := by
  induction k <;> simp [many,q, *] <;> omega
end Form

namespace Block

def form : Block → Form
  | mk k as cs =>
    Form.many k (Form.bigAnd ((as.map Form.atom) ++ cs.map fun c => Form.neg c.form))

theorem form_eval (b : Block) (ρ : Env S) : b.form.eval ρ ↔ b.eval ρ := by
  induction b using treeInd generalizing ρ with
  | node k as cs ih =>
    rw [form,Form.many_eval,eval_mk]
    apply bind_congr
    intro σ
    simp only [Form.bigAnd_eval,List.forall_mem_append,List.forall_mem_map,Form.eval,body]
    apply and_congr Iff.rfl
    exact forall_congr' fun c => forall_congr' fun hc => not_congr (ih c hc _)

theorem form_q (b : Block) : b.form.q = b.quant := by
  induction b using treeInd with
  | node k as cs ih =>
    rw [form,Form.many_q,Form.bigAnd_q,quant]
    simp only [List.map_append,List.map_map,Function.comp_def,Form.q,List.sum_append]
    have h : (as.map fun _ => 0 : List Nat).sum = 0 := by
      clear ih
      induction as <;> simp [*]
    rw [h, Nat.zero_add]
    exact congrArg (k + ·) (congrArg List.sum (List.map_congr_left fun c hc => ih c hc))

theorem form_holds (b : Block) : b.form.holds = (b.holds : S → Prop) :=
  funext fun _ => propext (b.form_eval _)

theorem few {b : Block} [Images S] (hq : b.quant ≤ 2) : Avoids (S := S) b.holds := by
  rw [←b.form_holds]
  exact two_bound (by rw [form_q];exact hq)

def Bad (S : Type u) [Frame S] (b : Block) : Prop := b.scope 1 ∧ ¬Avoids (S := S) b.holds

def Shortest (S : Type u) [Frame S] (b : Block) : Prop :=
  Bad S b ∧ ∀ c, Bad S c → b.weight ≤ c.weight

theorem reduce {budget : Nat} (h : ∀ b, Shortest S b → b.weight ≤ budget+3 → False) :
    Lower S budget := by
  intro p hp hl
  apply Classical.byContradiction
  intro hn
  have bad : Bad S p.block := by
    have e : p.block.holds = (p.holds : S → Prop) :=
      funext fun _ => propext (p.block_eval _)
    exact ⟨Form.block_scope hp,e.symm ▸ hn⟩
  obtain ⟨w,⟨b,hb,bw⟩,hm⟩ := least (P := fun w => ∃ c, Bad S c ∧ c.weight = w)
    ⟨_,p.block,bad,rfl⟩
  subst w
  have hmin : Shortest S b := ⟨hb,fun c hc => hm _ ⟨c,hc,rfl⟩⟩
  exact h b hmin (Nat.le_trans (hmin.2 _ bad) (by rw [Form.block_cost];omega))

end Block
end Rayo
