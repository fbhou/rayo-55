import Rayo.Named

/-! Deterministic parsing of the original symbol stream. The input length
supplies the recursion bound. The public reader accepts precisely the
serializations, with no trailing symbols. -/
namespace Rayo
open Rayo55 Rayo55.Frame
universe u
namespace Expr

abbrev Parsed := Option (Expr × List Token)

def closeWith (f : Expr → Expr) : Parsed → Parsed
  | some (p,.rb::rest) => some (f p,rest)
  | _ => none

def binary (read : List Token → Parsed) : Parsed → Parsed
  | some (p,.conj::rest) => closeWith (conj p) (read rest)
  | _ => none

def parse : Nat → List Token → Parsed
  | 0,_ => none
  | _+1,.var i::.eq::.var j::rest => some (.atom i j true,rest)
  | _+1,.var i::.mem::.var j::rest => some (.atom i j false,rest)
  | fuel+1,.ex::.var i::.lb::rest => closeWith (ex i) (parse fuel rest)
  | fuel+1,.lb::rest =>
    if rest.head? == some .neg then closeWith neg (parse fuel rest.tail)
    else binary (parse fuel) (parse fuel rest)
  | _+1,_ => none

theorem first (p : Expr) (rest : List Token) :
    (p.tokens++rest).head? ≠ some .neg := by
  cases p <;> simp [tokens]

theorem positive (p : Expr) : 0 < p.tokens.length := by
  cases p <;> simp [tokens] <;> omega

theorem parse_tokens (p : Expr) {fuel} (h : p.tokens.length ≤ fuel) (tail : List Token) :
    parse fuel (p.tokens ++ tail) = some (p,tail) := by
  induction p generalizing fuel tail with
  | atom i j e =>
    cases fuel
    · have := positive (atom i j e);omega
    · cases e <;> rfl
  | ex i p ih =>
    cases fuel with
    | zero => have := positive (ex i p);omega
    | succ k =>
      have h' : p.tokens.length ≤ k := by simp [tokens] at h;omega
      simp only [tokens,List.cons_append,List.nil_append,List.append_assoc]
      rw [parse,ih h']
      rfl
  | neg p ih =>
    cases fuel with
    | zero => have := positive (neg p);omega
    | succ k =>
      have h' : p.tokens.length ≤ k := by simp [tokens] at h;omega
      simp only [tokens,List.cons_append,List.nil_append,List.append_assoc]
      rw [parse]
      simp only [List.head?_cons,BEq.rfl,ite_true,List.tail_cons,ih h']
      rfl
  | conj p q ip iq =>
    cases fuel with
    | zero => have := positive (conj p q);omega
    | succ k =>
      simp only [tokens,List.length_append,List.length_cons,List.length_nil] at h
      have hp : p.tokens.length ≤ k := by omega
      have hq : q.tokens.length ≤ k := by omega
      simp only [tokens,List.cons_append,List.nil_append,List.append_assoc]
      rw [parse,ite_eq_right (fun e => first p _ (beq_iff_eq.mp e)),ip hp,binary,iq hq]
      rfl

def read (xs : List Token) : Option Expr :=
  (parse xs.length xs).bind fun (p,rest) =>
    if rest.isEmpty && decide (p.tokens = xs) then some p else none

theorem read_iff {p : Expr} {xs : List Token} :
    read xs = some p ↔ xs = p.tokens := by
  constructor
  · intro e
    obtain ⟨⟨q,r⟩,_,h⟩ := Option.bind_eq_some_iff.mp e
    dsimp only at h
    split at h
    · next he =>
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at he
      exact he.2.symm
    · contradiction
  · rintro rfl
    have h := parse_tokens p (Nat.le_refl _) []
    rw [List.append_nil] at h
    simp [read,h]

theorem tokens_injective {p q : Expr} (e : p.tokens = q.tokens) : p = q := by
  have hp : read p.tokens = some p := read_iff.mpr rfl
  exact Option.some.inj (hp.symm.trans (read_iff.mpr e))

theorem scope_from_free {p : Expr} {names : List Nat} (h : ∀ i, p.free i → i ∈ names) :
    p.within names := by
  induction p generalizing names with
  | atom a b _ => exact ⟨h a (.inl rfl),h b (.inr rfl)⟩
  | neg p ih => exact ih h
  | conj p q ip iq => exact ⟨ip fun i hi => h i (.inl hi),iq fun i hi => h i (.inr hi)⟩
  | ex j p ih =>
    apply ih
    intro i hi
    by_cases e : j = i
    · exact List.mem_cons.mpr (.inl e.symm)
    · exact List.mem_cons.mpr (.inr (h i ⟨e,hi⟩))

end Expr

def TokenName (S : Type u) [Frame S] (n m : Nat) :=
  ∃ xs : List Token, xs.length ≤ n ∧ ∃ p, Expr.read xs = some p ∧
    (∀ i, p.free i ↔ i = 0) ∧ UniqueAt p.holds (num m : S)

theorem tokens_iff (S : Type u) [Frame S] (n m : Nat) :
    TokenName S n m ↔ Named S n m := by
  rw [←onlyX_iff]
  constructor
  · rintro ⟨xs,hl,p,hp,hf,hu⟩
    rw [Expr.read_iff.mp hp] at hl
    exact ⟨p,Expr.scope_from_free (fun i hi => List.mem_singleton.mpr ((hf i).mp hi)),hf,hl,hu⟩
  · rintro ⟨p,_,hf,hl,hu⟩
    exact ⟨p.tokens,hl,p,Expr.read_iff.mpr rfl,hf,hu⟩

end Rayo
