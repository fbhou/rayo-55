import Rayo.Edit

/-! A local binding may be erased when a fixed rewrite of its occurrences
preserves satisfiability, in both directions, for each exterior assignment. -/
namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u}

def ExceptAt (i : Nat) (ρ σ : Env S) := ∀ j, j ≠ i → ρ j = σ j

theorem ExceptAt.symm {i : Nat} {ρ σ : Env S} (h : ExceptAt i ρ σ) :
    ExceptAt i σ ρ := fun j hj => (h j hj).symm

theorem ExceptAt.dropEq {i k : Nat} {ρ σ : Env S} (h : ExceptAt i ρ σ) (hi : i < k) :
    drop k ρ = drop k σ := by
  funext j
  exact h _ (by omega)

theorem Above.except {i d : Nat} {ρ σ ξ η : Env S}
    (h : Above d ρ σ ξ η) (e : ExceptAt i ρ σ) : ExceptAt (i+d) ξ η := by
  intro j hj
  by_cases lt : j < d
  · exact h.2.2 j lt
  · have he := e (j-d) (by omega)
    rw [←h.1,←h.2.1] at he
    simpa only [drop, Nat.sub_add_cancel (Nat.le_of_not_gt lt)] using he

def cut (i j : Nat) := if j < i then j else j-1
def skip (i j : Nat) := if j < i then j else j+1

theorem cut_bound {i k n : Nat} (hi : i < k) (hn : 0 < n) (j : Nat) (hj : j < k+n) :
    cut i j < k-1+n := by
  unfold cut
  split <;> omega

theorem cut_drop {i k : Nat} (hi : i < k) (ρ : Env S) :
    drop k (ρ ∘ cut i) = drop (k-1) ρ := by
  funext j
  simp only [drop,Function.comp_apply,cut]
  split
  · omega
  · congr 1;omega

theorem skip_drop {i k : Nat} (hi : i < k) (ρ : Env S) :
    drop (k-1) (ρ ∘ skip i) = drop k ρ := by
  funext j
  simp only [drop,Function.comp_apply,skip]
  split
  · omega
  · congr 1;omega

theorem skip_cut (i : Nat) (ρ : Env S) : ExceptAt i ρ (ρ ∘ skip i ∘ cut i) := by
  intro j hj
  simp only [Function.comp_apply,skip,cut]
  congr 1
  split <;> first | omega | split <;> omega

def changeAt (i : Nat) (v : S) (ρ : Env S) : Env S := fun j => if j = i then v else ρ j

theorem except_change (i : Nat) (v : S) (ρ : Env S) : ExceptAt i ρ (changeAt i v ρ) :=
  fun j hj => by simp [changeAt,hj]

theorem Above.left {d : Nat} {ρ σ ξ η : Env S} (h : Above d ρ σ ξ η) (i : Nat) :
    ξ (i+d) = ρ i := congrFun h.1 i
theorem Above.right {d : Nat} {ρ σ ξ η : Env S} (h : Above d ρ σ ξ η) (i : Nat) :
    η (i+d) = σ i := congrFun h.2.1 i

namespace Block
variable [Frame S] {C : Env S → Prop} {n k i : Nat} {as : List Atom} {cs : List Block}

theorem Tight.cannot_drop (h : Tight n C (.mk k as cs)) (hi : i < k)
    (f : Rewrite) (hf : Bounded (k+n) f)
    (forward : ∀ ρ σ : Env S, ExceptAt i ρ σ → body as cs eval ρ →
      ∀ e ∈ events as cs, Preserves unchanged f ρ σ e)
    (reverse : ∀ ρ : Env S, ∃ σ, ExceptAt i ρ σ ∧
      ∀ e ∈ events as cs, Preserves f unchanged ρ σ e) : False := by
  let ats := as.map (f 0)
  let kids := cs.map (·.edit f 0)
  let d := relabel (k-1) ats kids (cut i)
  have sh := h.valid
  rw [scope] at sh
  have sd : d.scope n := by
    simp only [d,relabel,ats,kids,scope,List.forall_mem_map]
    constructor
    · intro a ha
      have hs : (f 0 a).within (k+n) := by
        have := hf 0 a (by simpa using sh.1 a ha)
        simpa using this
      exact ⟨cut_bound hi h.nonzero _ hs.1,cut_bound hi h.nonzero _ hs.2⟩
    · intro c hc
      have hs : (c.edit f 0).scope (k+n) := by
        have := edit_scope (b := c) (d := 0) (by simpa using sh.2 c hc) hf
        simpa using this
      exact scope_rename hs (cut_bound hi h.nonzero)
  have w := h.shorten sd (by
    intro τ _
    unfold d
    rw [relabel_eval,eval_mk]
    constructor
    · rintro ⟨ρ,e,hρ⟩
      obtain ⟨σ,he,hs⟩ := reverse (ρ ∘ cut i)
      exact ⟨σ,(he.dropEq hi).symm.trans ((cut_drop hi ρ).trans e),
        (edited_same _ _ _).mp (edited_transfer hs hρ)⟩
    · rintro ⟨ρ,e,hρ⟩
      exact ⟨ρ ∘ skip i,(skip_drop hi ρ).trans e,edited_transfer
        (forward ρ _ (skip_cut i ρ) hρ) ((edited_same _ _ _).mpr hρ)⟩)
  simp only [d,relabel_weight,weight,ats,kids,List.length_map,List.map_map,
    Function.comp_def,edit_weight] at w
  omega

def touches (i : Nat) (e : Event) := e.a.l = i+e.d ∨ e.a.r = i+e.d

theorem unaffected {i : Nat} {ρ σ : Env S} {e : Event}
    (he : ExceptAt i ρ σ) (h : ¬touches i e) {f g : Rewrite}
    (hf : f e.d e.a = e.a) (hg : g e.d e.a = e.a) : Preserves f g ρ σ e := by
  intro ξ η hξ
  have t := hξ.except he
  rw [hf,hg]
  exact .of_iff (Atom.eval_congr (t _ (fun eq => h (.inl eq))) (t _ (fun eq => h (.inr eq))))

theorem Tight.used (h : Tight n C (.mk k as cs)) (hi : i < k) :
    ∃ e ∈ events as cs, touches i e := by
  apply Classical.byContradiction
  intro hn
  refine h.cannot_drop hi unchanged (fun _ _ z => z) ?_ ?_
  · exact fun ρ σ he _ e hmem => unaffected he (fun ht => hn ⟨e,hmem,ht⟩) rfl rfl
  · exact fun ρ => ⟨ρ,(fun _ _ => rfl),fun e hmem =>
      unaffected (i := i) (fun _ _ => rfl) (fun ht => hn ⟨e,hmem,ht⟩) rfl rfl⟩

end Block
end Rayo
