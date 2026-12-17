import A211384Band18Digits

/-!
# Packed integer sums for the eight invertible residue classes modulo 24
-/
noncomputable section
namespace A211384AP19
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

open A211384Band18 (base rep pick offset pick_rep pick_add)

def col (r : ℕ) : ℕ :=
  match r%24 with
  | 1 => 0
  | 5 => 1
  | 7 => 2
  | 11 => 3
  | 13 => 4
  | 17 => 5
  | 19 => 6
  | 23 => 7
  | _ => 8

structure Row where
  d : ℕ
  plus : ℕ
  minus : ℕ
  cap : ℕ
  e₀ : ℕ
  e₁ : ℕ
  e₂ : ℕ
  e₃ : ℕ
  e₄ : ℕ
  e₅ : ℕ
  e₆ : ℕ
  e₇ : ℕ

def Row.get (r : Row) (n : ℕ) : ℕ :=
  match n%24 with
  | 0 | 23 => r.e₀
  | 1 | 2 | 3 | 4 => r.e₁
  | 5 | 6 => r.e₂
  | 7 | 8 | 9 | 10 => r.e₃
  | 11 | 12 => r.e₄
  | 13 | 14 | 15 | 16 => r.e₅
  | 17 | 18 => r.e₆
  | _ => r.e₇

def Row.entry (r : Row) (n i : ℕ) := pick (r.get n) (col i)

def Row.item (r : Row) (n : ℕ) :=
  let j := n/r.d
  r.get j + (if point j = 1 then r.plus else r.minus)*rep

def pack (n : ℕ) : List Row → ℕ
  | [] => 0
  | r::rs => r.item n + pack n rs

theorem col_le (i : ℕ) : col i < 9 := by unfold col;split <;> decide

def Good (r : Row) : Prop :=
  0<r.d ∧ r.plus ≤ offset ∧ r.minus ≤ offset ∧ r.cap ≤ offset ∧
  ∀ i : Fin 24, r.entry 0 i.val = offset ∧
    ∀ n : Fin 24, r.entry n.val i.val + r.plus ≤ offset + r.cap ∧
      r.entry (n.val+1) i.val + offset = r.entry n.val i.val +
        r.entry 1 ((n.val+1)*i.val)

instance (r : Row) : Decidable (Good r) := by unfold Good;infer_instance

def clean : List Row → Bool
  | [] => true
  | r::rs => decide (Good r) && clean rs

def totalCap : List Row → ℕ
  | [] => 0
  | r::rs => r.cap + totalCap rs

def bias : List Row → ℕ
  | [] => 0
  | r::rs => offset + r.minus + bias rs

theorem col_mod (i : ℕ) : col (i%24) = col i := by
  unfold col
  rw [Nat.mod_mod]

theorem entry_mod (r : Row) (n i : ℕ) : r.entry (n%24) (i%24) = r.entry n i := by
  rw [Row.entry,Row.entry,col_mod]
  unfold Row.get
  rw [Nat.mod_mod]

theorem Good.zero (h : Good r) (i : ℕ) : r.entry 0 i=offset := by
  rw [←entry_mod]
  exact (h.2.2.2.2 ⟨i%24,by omega⟩).1

theorem Good.bound (h : Good r) (n i : ℕ) :
    r.entry n i+r.plus ≤ offset+r.cap := by
  rw [←entry_mod]
  exact ((h.2.2.2.2 ⟨i%24,by omega⟩).2 ⟨n%24,by omega⟩).1

theorem Good.step (h : Good r) (n i : ℕ) :
    r.entry (n+1) i + offset = r.entry n i + r.entry 1 ((n+1)*i) := by
  have e := ((h.2.2.2.2 ⟨i%24,by omega⟩).2 ⟨n%24,by omega⟩).2
  change r.entry (n%24+1) (i%24) + offset = r.entry (n%24) (i%24) +
    r.entry 1 ((n%24+1)*(i%24)) at e
  rw [entry_mod,←entry_mod r (n%24+1),Nat.mod_mod,
    show (n%24+1)%24=(n+1)%24 by omega,entry_mod,←entry_mod r 1,Nat.mul_mod,
    show (n%24+1)%24=(n+1)%24 by omega,Nat.mod_mod,←Nat.mul_mod,entry_mod] at e
  exact e

end A211384AP19
#print axioms A211384AP19.Good.step
