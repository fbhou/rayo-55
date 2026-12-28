import Rayo.Diagrams
import Rayo.Normalize

namespace Rayo
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]

structure Matrix where
  qs : List Bool
  body : Form

def Form.front : Form → Matrix
  | .atom a => ⟨[],.atom a⟩
  | .ex p =>
    let m := p.front
    ⟨true::m.qs,m.body⟩
  | .neg p =>
    let m := p.front
    ⟨m.qs.map (!·),.neg m.body⟩
  | .conj p t =>
    let l := p.front
    let r := t.front
    ⟨l.qs++r.qs,Form.join l.qs.length r.qs.length l.body r.body⟩

theorem Form.front_ok (p : Form) : Front p p.front.qs p.front.body := by
  induction p with
  | atom a => exact .atom _
  | neg p ih => exact .neg ih
  | ex p ih => exact .ex ih
  | conj p t ip it => exact .conj ip it

def oriented (p : Bool) (b : Block) : Form := if p then b.form else .neg b.form

theorem oriented_iff (p : Bool) (b : Block) (x : S) :
    (oriented p b).holds x ↔ (if p then b.holds x else ¬b.holds x) := by
  cases p
  · exact not_congr (b.form_eval _)
  · exact b.form_eval _

namespace Diagram

/-- In the context after three binders, the last one has index zero. -/
def place : Nat → Pt
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | _+3 => 0

def test (d : Diagram) : Form → Bool
  | .atom a => d (place a.l) (place a.r) == (if a.eq then .same else .inside)
  | .neg p => !(test d p)
  | .conj p t => test d p && test d t
  | .ex _ => false

theorem test_iff (f : Form) (q : f.q = 0) {ρ : Env S} {v : Pt → S}
    (e : ∀ i, v (place i) = ρ i) : test (diagram v) f ↔ f.eval ρ := by
  induction f with
  | atom a =>
    cases h : a.eq <;> simp [test,diagram,Form.eval,Atom.eval,h,e]
  | neg p ih => simp [test,Form.eval,Bool.eq_false_iff,ih q]
  | conj p t ip it =>
    rw [Form.q] at q
    simp [test,Form.eval,ip (by omega),it (by omega)]
  | ex p ih => simp [Form.q] at q

def implies (domain : Domain) (a b : Form) :=
  let left := a.front
  let right := b.front
  left.qs.length == 3 && left.qs == right.qs &&
    domain.rows.all fun d => !(test d left.body) || test d right.body

omit [Frame S] in
theorem quant_mono (p : Bool) {A B : S → Prop} (e : ∀ x, A x → B x) :
    quantify p A → quantify p B := by
  cases p
  · exact fun h x => e x (h x)
  · exact fun ⟨x,hx⟩ => ⟨x,e x hx⟩

theorem transfer {domain : Domain} {a b : Form} {x : S}
    (ok : implies domain a b) (hx : domain.holds x) : a.holds x → b.holds x := by
  simp only [implies,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨len,seq⟩,bound⟩ := ok
  unfold Form.holds
  rw [a.front_ok.sem,b.front_ok.sem,←seq]
  generalize hq : a.front.qs = qs
  rw [hq] at len
  match qs with
  | [i,j,k] =>
    apply quant_mono i
    intro u
    apply quant_mono j
    intro v
    apply quant_mono k
    intro w
    let ρ := push w (push v (push u (fun _ => x)))
    let vs : Pt → S := fun i => ρ (3-i.val)
    have alignment : ∀ t, vs (place t) = ρ t := by
      intro t
      match t with
      | 0 | 1 | 2 | _+3 => rfl
    have good := bound _ (occurs vs hx)
    rw [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff] at good
    intro h
    have ta := (test_iff _ a.front_ok.spec.2.1 alignment).mpr h
    exact (test_iff _ b.front_ok.spec.2.1 alignment).mp (good.resolve_left fun hn => hn ta)
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

end Diagram
end Rayo
