import Rayo.Checker.Table

namespace Rayo.Checker
open Rayo55 Rayo55.Frame
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

/-- A complete description as a list of direct members and unions of named
sets. The replayer gives every private marker its own explicit name. -/
structure Listing where
  name : Nat
  entries : Mask
  covers : Mask := 0
  deriving Repr

def Listing.Ok (l : Listing) (ρ : Env S) :=
  ∀ x, x ∈ᵥ ρ l.name → (∃ j, has l.entries j ∧ x = ρ j) ∨
    (∃ j, has l.covers j ∧ x ∈ᵥ ρ j)

structure Info where
  size : Nat
  pred : Nat := 0
  limit : Nat := 0
  lists : List Listing := []
  deriving Repr

structure Info.Ok (w : Info) (ρ : Env S) : Prop where
  empty : ρ 0 = zero
  unit : ρ 1 = sing zero
  pred : w.pred ≠ 0 → ∃ n, ρ w.pred = num n ∧ ρ (w.pred+1) = num (n+1)
  limit : w.limit ≠ 0 → Limit (ρ w.limit)
  lists : ∀ l ∈ w.lists, l.Ok ρ

structure World where
  info : Info
  tab : Table

def World.Ok (w : World) (ρ : Env S) := w.info.Ok ρ ∧ w.tab.Ok ρ

def Agree (n : Nat) (ρ σ : Env S) := ∀ i, i < n → ρ i = σ i

omit [Frame S] in
theorem agree_refl (n : Nat) (ρ : Env S) : Agree n ρ ρ := fun _ _ => rfl

omit [Frame S] in
theorem Agree.weaken {i j : Nat} {ρ σ : Env S} (h : Agree j ρ σ) (le : i ≤ j) :
    Agree i ρ σ := fun _ hu => h _ (Nat.lt_of_lt_of_le hu le)

omit [Frame S] in
theorem Agree.chain {n : Nat} {ρ σ τ : Env S} (h : Agree n ρ σ) (g : Agree n σ τ) :
    Agree n ρ τ := fun i hi => (h i hi).trans (g i hi)

def World.Stable (w : World) (ρ : Env S) := ∀ σ, Agree w.info.size ρ σ → w.Ok σ

theorem World.Stable.ok {w : World} {ρ : Env S} (h : w.Stable ρ) : w.Ok ρ :=
  h _ (agree_refl _ _)

namespace Table
variable {ρ : Env S} {t : Table} {r : Kind} {i j m : Nat}

theorem Ok.bit (h : t.Ok ρ) (e : has (t.get r i) j) : r.means (ρ i) (ρ j) := h r i j e

theorem Ok.loop {f : Table → Nat → Table} {n : Nat} (h : t.Ok ρ)
    (step : ∀ b i, Ok b ρ → i < n → Ok (f b i) ρ) : (Checker.loop f n t).Ok ρ :=
  loop_inv (P := fun q : Table => q.Ok ρ) h step

theorem Ok.bits {f : Table → Nat → Table} (h : t.Ok ρ)
    (step : ∀ b i, Ok b ρ → has m i → Ok (f b i) ρ) : (eachBit m t f).Ok ρ :=
  bits_inv (P := fun q : Table => q.Ok ρ) h step

theorem Ok.guard {g : Bool} {u : Table} (h : t.Ok ρ) (step : g → u.Ok ρ) :
    (if g then u else t).Ok ρ := by
  split
  · exact step ‹_›
  · exact h

/-- Propagate all facts across one equality. -/
@[inline] def rowCopy (t : Table) (i j : Nat) : Table :=
  t.put .same i (t.get .same j) |>.put .diff i (t.get .diff j) |>.put
    .inside i (t.get .inside j) |>.put .out i (t.get .out j) |>.put .sub i (t.get .sub j)
     |>.put .apart i (t.get .apart j) |>.put .path i (t.get .path j)

theorem Ok.rowCopy (h : t.Ok ρ) (e : ρ i = ρ j) : (t.rowCopy i j).Ok ρ := by
  have aux (r : Kind) : ∀ k, has (t.get r j) k → r.means (ρ i) (ρ k) :=
    fun k v => e.symm ▸ h.bit v
  unfold Table.rowCopy
  exact ((((((h.put (aux .same)).put (aux .diff)).put (aux .inside)).put (aux .out)).put
    (aux .sub)).put (aux .apart)).put (aux .path)

@[inline] def col (t : Table) (r : Kind) (k i : Nat) (same : Mask) : Table :=
  if t.atBit r k i then t.put r k same else t

theorem Ok.col (h : t.Ok ρ) (eq : ∀ j, has m j → ρ i = ρ j) (k : Nat) (r : Kind) :
    (t.col r k i m).Ok ρ := by
  unfold Table.col
  apply h.guard
  intro e
  apply h.put
  intro j hj
  rw [←eq j hj]
  exact h _ _ _ e

@[inline] def colCopy (t : Table) (i : Nat) (same : Mask) (k : Nat) : Table :=
  t.col .same k i same |>.col .diff k i same |>.col .inside k i same |>.col .out k i same
    |>.col .sub k i same |>.col .apart k i same |>.col .path k i same

theorem Ok.colCopy (h : t.Ok ρ) (eq : ∀ j, has m j → ρ i = ρ j) (k : Nat) :
    (t.colCopy i m k).Ok ρ := by
  unfold Table.colCopy
  exact ((((((h.col eq k .same).col eq k .diff).col eq k .inside).col eq k .out).col eq k .sub).col
    eq k .apart).col eq k .path

def aliases (size : Nat) (t : Table) (i : Nat) : Table :=
  let same := t.get .same i
  if same == one i || same == 0 then t else
    let u := eachBit same t fun u j => u.rowCopy i j
    let v := u.col .ord 0 i same
    loop (fun q k => q.colCopy i same k) size v

theorem Ok.aliases (h : t.Ok ρ) (size i : Nat) : (Table.aliases size t i).Ok ρ := by
  unfold Table.aliases
  dsimp only
  split
  · exact h
  · have eq : ∀ j, has (t.get .same i) j → ρ i = ρ j := fun j e => h.same e
    apply Ok.loop
    · apply Ok.col _ eq
      exact h.bits (fun _ _ hu hj => hu.rowCopy (eq _ hj))
    · exact fun _ _ hv _ => hv.colCopy eq _

end Table
end Rayo.Checker
