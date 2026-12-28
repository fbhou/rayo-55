import Rayo.Local

namespace Rayo.Block
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S] {C : Env S → Prop}
    {n k : Nat} {as : List Atom} {cs l r : List Block} {a b : Block}

theorem Tight.not_empty (h : Tight n C (.mk k as cs)) :
    as.length + cs.length > 0 := by
  by_cases e : as = [] ∧ cs = []
  · obtain ⟨rfl,rfl⟩ := e
    obtain ⟨ρ,_,hn⟩ := h.no
    exact (hn (eval_mk.mpr ⟨takeFrom k ρ ρ,drop_take _ _ _,by simp [body]⟩)).elim
  · simp only [Nat.pos_iff_ne_zero]
    intro hz
    have el : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    have er : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact e ⟨el,er⟩

theorem body_bind_one {k as cs} (ρ : Env S) :
    (mk k as cs).eval ρ ↔ bind k (mk 0 as cs).eval ρ := by
  rw [eval_mk]
  exact bind_congr fun σ => by rw [eval_mk,bind_zero]

def addBind (k : Nat) : Block → Block
  | mk j bs ds => mk (j+k) bs ds

theorem addBind_scope {b : Block} (h : b.scope (k+n)) : (addBind k b).scope n := by
  cases b
  simpa only [addBind,scope,Nat.add_assoc] using h

@[simp] theorem addBind_weight (b : Block) : (addBind k b).weight = b.weight + 4*k := by
  cases b
  simp only [addBind,weight]
  omega

theorem addBind_eval (b : Block) (ρ : Env S) : (addBind k b).eval ρ ↔ bind k b.eval ρ := by
  cases b with | mk j bs ds =>
  rw [addBind,eval_mk]
  constructor
  · rintro ⟨σ,e,h⟩
    exact ⟨drop j σ,by rw [drop_drop,e],eval_mk.mpr ⟨σ,rfl,h⟩⟩
  · rintro ⟨σ,e,h⟩
    obtain ⟨τ,d,p⟩ := eval_mk.mp h
    exact ⟨τ,by rw [←drop_drop,d,e],p⟩

theorem Tight.no_double (h : Tight n C (.mk k as cs)) :
    Block.mk 0 [] [b] ∉ cs := by
  intro hb
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hb
  obtain ⟨hs,ht⟩ := (scope_extract _ _ _ _ _ _).mp h.valid
  have sb : b.scope (k+n) := by simpa [scope] using ht
  let a := Block.mk 0 as (l++r)
  have sa : a.scope (k+n) := by simpa [a,scope] using hs
  have sh := h.shorten (addBind_scope (scope_join sa sb)) (by
    intro ρ _
    rw [addBind_eval,eval_mk]
    apply bind_congr
    intro σ
    rw [eval_join,body_extract,eval_not,Classical.not_not]
    exact and_congr (by rw [eval_mk,bind_zero]) Iff.rfl)
  rw [addBind_weight,weight_join] at sh
  simp only [a,weight,List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_nil,
    List.map_nil,List.sum_nil] at sh
  omega

theorem Tight.siblings (h : Tight n C (.mk k as (l++a::b::r))) :
    ¬Lex (b.stamp ++ a.stamp) (a.stamp ++ b.stamp) := by
  intro lt
  let v := Block.mk k as (l++b::a::r)
  have s : v.scope n := by
    have hs := h.valid
    simp only [v,scope,List.forall_mem_append,List.forall_mem_cons] at hs ⊢
    exact ⟨hs.1,hs.2.1,hs.2.2.2.1,hs.2.2.1,hs.2.2.2.2⟩
  have w : v.weight = (Block.mk k as (l++a::b::r)).weight := by
    simp only [v,weight,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  have eq : v.stamp.length = (Block.mk k as (l++a::b::r)).stamp.length := by
    simp only [v,stamp,List.flatMap_append,List.flatMap_cons,List.length_cons,List.length_append]
    omega
  refine h.optimal v s ?_ (.inr ⟨w,eq,?_⟩)
  · intro ρ _
    unfold v
    rw [eval_mk,eval_mk]
    apply bind_congr
    intro σ
    simp only [body,List.forall_mem_append,List.forall_mem_cons]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_left_comm))
  · simp only [v,stamp,List.flatMap_append,List.flatMap_cons,List.length_cons,List.length_append]
    have hl := lex_right lt (by simp [Nat.add_comm]) (r.flatMap stamp)
    rw [List.append_assoc,List.append_assoc] at hl
    exact .cons (.cons (.cons (lex_left (lex_left hl _) _)))

theorem Tight.unique_child (h : Tight n C (.mk k as (l++a::r))) : a ∉ l++r := by
  obtain ⟨σ,hc,hσ⟩ := h.kid.yes
  exact fun ha => hc.2.2 a ha hσ

theorem Tight.force (h : Tight n C (.mk k as cs)) :
    ∃ σ, C (drop k σ) ∧ body as cs eval σ := by
  obtain ⟨ρ,hρ,he⟩ := h.yes
  obtain ⟨σ,e,hσ⟩ := eval_mk.mp he
  subst ρ
  exact ⟨σ,hρ,hσ⟩

end Rayo.Block
