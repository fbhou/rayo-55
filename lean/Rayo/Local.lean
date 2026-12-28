import Rayo.Minimal

namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]
namespace Block

def relabel (k : Nat) (as : List Atom) (cs : List Block) (f : Nat → Nat) :=
  mk k (as.map (·.rename f)) (cs.map (·.rename f))

theorem relabel_scope {k n : Nat} {as : List Atom} {cs : List Block} {f : Nat → Nat}
    (h : (mk k as cs).scope n) (hf : ∀ i, i < k+n → f i < k+n) :
    (relabel k as cs f).scope n := by
  rw [scope] at h
  simp only [relabel,scope,List.forall_mem_map]
  exact ⟨fun a ha => ⟨hf _ (h.1 a ha).1,hf _ (h.1 a ha).2⟩,
         fun c hc => scope_rename (h.2 c hc) hf⟩

theorem relabel_weight (k : Nat) (as : List Atom) (cs : List Block) (f : Nat → Nat) :
    (relabel k as cs f).weight = (mk k as cs).weight := by
  simp [relabel,weight,Function.comp_def]

theorem relabel_eval (k : Nat) (as : List Atom) (cs : List Block) (f : Nat → Nat) (ρ : Env S) :
    (relabel k as cs f).eval ρ ↔ bind k (fun σ => body as cs eval (σ ∘ f)) ρ := by
  unfold relabel
  rw [eval_mk]
  exact bind_congr fun _ => body_rename _ _ _ _

@[simp] theorem stamp_rename_len (a : Block) (f : Nat → Nat) :
    (a.rename f).stamp.length = a.stamp.length := by
  induction a using treeInd generalizing f with
  | node k as cs ih =>
    simp only [rename,stamp,List.length_cons,List.length_append,List.length_map,List.length_flatMap,
      List.map_map,Function.comp_def]
    have e := List.map_congr_left (l := cs) fun c hc => ih c hc (lifts k f)
    rw [e]

theorem relabel_stamp_len (k : Nat) (as : List Atom) (cs : List Block) (f : Nat → Nat) :
    (relabel k as cs f).stamp.length = (mk k as cs).stamp.length := by
  simp [relabel,stamp,List.length_flatMap,Function.comp_def]

theorem body_extract_atom (l r : List Atom) (a : Atom) (cs : List Block) (σ : Env S) :
    body (l++a::r) cs eval σ ↔ body (l++r) cs eval σ ∧ a.eval σ := by
  simp only [body,List.forall_mem_append,List.forall_mem_cons]
  exact ⟨fun ⟨⟨i,h,j⟩,p⟩ => ⟨⟨⟨i,j⟩,p⟩,h⟩,fun ⟨⟨⟨i,j⟩,p⟩,h⟩ => ⟨⟨i,h,j⟩,p⟩⟩

variable {n k : Nat} {C : Env S → Prop} {as l r : List Atom} {cs : List Block} {a b : Atom}

theorem Tight.drop_atom (h : Tight n C (.mk k (l++a::r) cs)) :
    ∃ σ, C (drop k σ) ∧ body (l++r) cs eval σ ∧ ¬(Block.mk k (l++a::r) cs).eval (drop k σ) := by
  apply Classical.byContradiction
  intro bad
  have s := h.valid
  simp only [scope,List.forall_mem_append,List.forall_mem_cons] at s
  have s' : (Block.mk k (l++r) cs).scope n := by
    simp only [scope,List.forall_mem_append]
    exact ⟨⟨s.1.1,s.1.2.2⟩,s.2⟩
  have he := h.shorten s' (by
    intro ρ hρ
    constructor
    · intro he
      obtain ⟨σ,e,hσ⟩ := eval_mk.mp he
      subst ρ
      exact Classical.byContradiction fun hn => bad ⟨σ,hρ,hσ,hn⟩
    · intro he
      obtain ⟨σ,e,hσ⟩ := eval_mk.mp he
      exact eval_mk.mpr ⟨σ,e,((body_extract_atom _ _ _ _ _).mp hσ).1⟩)
  simp only [weight,List.length_append,List.length_cons] at he
  omega

theorem Tight.essential (h : Tight n C (.mk k (l++a::r) cs)) :
    ∃ σ, C (drop k σ) ∧ body (l++r) cs eval σ ∧ ¬a.eval σ := by
  obtain ⟨σ,hc,hs,hn⟩ := h.drop_atom
  exact ⟨σ,hc,hs,fun ha => hn (eval_mk.mpr ⟨σ,rfl,(body_extract_atom _ _ _ _ _).mpr ⟨hs,ha⟩⟩)⟩

theorem Tight.no_self (h : Tight n C (.mk k as cs)) (ha : a ∈ as) : a.l ≠ a.r := by
  intro e
  by_cases ht : a.eq
  · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ha
    obtain ⟨σ,_,_,hn⟩ := h.essential
    exact hn (by simp [Atom.eval,ht,e])
  · obtain ⟨ρ,_,he⟩ := h.yes
    obtain ⟨σ,_,hp⟩ := eval_mk.mp he
    have z := hp.1 a ha
    simp [Atom.eval,ht,e,ir] at z

theorem Tight.no_local_eq_left (h : Tight n C (.mk k as cs))
    (ha : a ∈ as) (het : a.eq) : k ≤ a.l := by
  apply Nat.le_of_not_gt
  intro lt
  have ne := h.no_self ha
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ha
  let f (i : Nat) := if i = a.l then a.r else i
  have df (σ : Env S) : drop k (σ ∘ f) = drop k σ := by
    funext i
    simp [drop,f,show i+k ≠ a.l by omega]
  have s := h.valid
  have au := (show (∀ z ∈ l++a::r, z.within (k+n)) ∧ (∀ c ∈ cs, c.scope (k+n)) from by rwa [scope] at s).1 a ha
  have sv : (Block.mk k (l++r) cs).scope n := by
    simp only [scope,List.forall_mem_append,List.forall_mem_cons] at s ⊢
    exact ⟨⟨s.1.1,s.1.2.2⟩,s.2⟩
  have sf : ∀ i, i < k+n → f i < k+n := by
    intro i hi
    unfold f
    split
    · exact au.2
    · exact hi
  have sh := h.shorten (relabel_scope sv sf) (by
    intro ρ _
    rw [relabel_eval,eval_mk]
    constructor
    · rintro ⟨σ,e,hs⟩
      refine ⟨σ ∘ f,(df σ).trans e,(body_extract_atom _ _ _ _ _).mpr ⟨hs,?_⟩⟩
      simp [Atom.eval,het,f,Ne.symm ne]
    · rintro ⟨σ,e,hs⟩
      obtain ⟨hb,he⟩ := (body_extract_atom _ _ _ _ _).mp hs
      simp only [Atom.eval,het,ite_true] at he
      have eq : σ ∘ f = σ := by
        funext i
        simp only [Function.comp_apply,f]
        split
        · next u => subst i;exact he.symm
        · rfl
      exact ⟨σ,e,by simp only [eq];exact hb⟩)
  rw [relabel_weight] at sh
  simp only [weight,List.length_append,List.length_cons] at sh
  omega

theorem Tight.eq_flip (h : Tight n C (.mk k (l++a::r) cs)) (he : a.eq) :
    a.key ≤ (Atom.mk a.r a.l true).key := by
  let t := Atom.mk a.r a.l true
  have s := h.valid
  simp only [scope,List.forall_mem_append,List.forall_mem_cons] at s
  have st : (Block.mk k (l++t::r) cs).scope n := by
    simp only [scope,List.forall_mem_append,List.forall_mem_cons]
    exact ⟨⟨s.1.1,⟨s.1.2.1.2,s.1.2.1.1⟩,s.1.2.2⟩,s.2⟩
  apply Nat.le_of_not_gt
  intro bad
  refine h.optimal _ st ?_ (.inr ⟨by simp [weight],by simp [stamp],?_⟩)
  · intro ρ _
    rw [eval_mk,eval_mk]
    apply bind_congr
    intro σ
    rw [body_extract_atom,body_extract_atom]
    exact and_congr Iff.rfl (by simp [Atom.eval,t,he,eq_comm])
  · simp only [stamp,List.length_append,List.length_cons,List.map_append,List.map_cons,List.append_assoc]
    exact .cons (.cons (.cons (lex_left (.rel bad) _)))

theorem Tight.eq_ok (h : Tight n C (.mk k as cs)) (ha : a ∈ as) (he : a.eq) :
    k ≤ a.l ∧ a.l < a.r := by
  have lo := h.no_local_eq_left ha he
  have ne := h.no_self ha
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ha
  have := h.eq_flip he
  simp [Atom.key,he] at this
  omega

theorem Tight.no_repeat (h : Tight n C (.mk k (l++a::r) cs)) : a ∉ l++r := by
  obtain ⟨σ,_,hs,hn⟩ := h.essential
  exact fun ha => hn (hs.1 a ha)

theorem Tight.ordered (h : Tight n C (.mk k (l++a::r++b::as) cs)) : a.key ≤ b.key := by
  have s := h.valid
  let t := l++b::r++a::as
  have st : (Block.mk k t cs).scope n := by
    simp only [scope,List.forall_mem_append,List.forall_mem_cons,t] at s ⊢
    exact ⟨⟨⟨s.1.1.1,s.1.2.1,s.1.1.2.2⟩,s.1.1.2.1,s.1.2.2⟩,s.2⟩
  apply Nat.le_of_not_gt
  intro bad
  refine h.optimal _ st ?_ (.inr ⟨by simp [weight,t],by simp [stamp,t],?_⟩)
  · intro ρ _
    rw [eval_mk,eval_mk]
    apply bind_congr
    intro σ
    simp only [body,List.forall_mem_append,List.forall_mem_cons,t]
    exact and_congr ⟨fun ⟨⟨p,q,r⟩,s,t⟩ => ⟨⟨p,s,r⟩,q,t⟩,fun ⟨⟨p,q,r⟩,s,t⟩ => ⟨⟨p,s,r⟩,q,t⟩⟩ Iff.rfl
  · simp only [t,stamp,List.length_append,List.length_cons,List.map_append,List.map_cons,List.append_assoc]
    exact .cons (.cons (.cons (lex_left (.rel bad) _)))

theorem Tight.permute (h : Tight n C (.mk k as cs)) (f : Nat → Nat) (fix : ∀ i, k ≤ i → f i = i)
    (inv : ∀ i, f (f i) = i) :
    ¬Lex (relabel k as cs f).stamp (Block.mk k as cs).stamp := by
  have hf : ∀ i, i < k+n → f i < k+n := by
    intro i hi
    by_cases h : f i < k
    · omega
    · have := (fix (f i) (Nat.le_of_not_gt h)).symm.trans (inv i)
      omega
  have df (σ : Env S) : drop k (σ ∘ f) = drop k σ := by
    funext i
    simp [drop,fix (i+k) (by omega)]
  intro lex
  refine h.optimal _ (relabel_scope h.valid hf) ?_
    (.inr ⟨relabel_weight _ _ _ _,relabel_stamp_len _ _ _ _,lex⟩)
  intro ρ _
  rw [relabel_eval,eval_mk]
  constructor
  · rintro ⟨σ,e,hσ⟩
    exact ⟨_,(df σ).trans e,hσ⟩
  · rintro ⟨σ,e,hσ⟩
    have ee : (σ ∘ f) ∘ f = σ := by funext i; simp [inv]
    exact ⟨σ ∘ f,(df σ).trans e,by simp only [ee];exact hσ⟩

end Block
end Rayo
