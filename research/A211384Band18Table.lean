import A211384APSplitBudget

/-!
# Packed integer sums for the eight odd residue classes
-/
noncomputable section
namespace A211384Band18
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

/-- Store eight odd columns and one even column in base 10^12. -/
def base : ℕ := 1000000000000
def rep : ℕ := (base^9-1)/(base-1)
def pick (w : ℕ) : ℕ → ℕ
  | 0 => w%base
  | j+1 => pick (w/base) j

def col (r : ℕ) : ℕ := if r%2=0 then 8 else r%16/2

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

def offset : ℕ := 300000000

def Row.get (r : Row) (n : ℕ) : ℕ :=
  match (n+1)%16/2 with
  | 0 => r.e₀
  | 1 => r.e₁
  | 2 => r.e₂
  | 3 => r.e₃
  | 4 => r.e₄
  | 5 => r.e₅
  | 6 => r.e₆
  | _ => r.e₇

def Row.entry (r : Row) (n i : ℕ) := pick (r.get n) (col i)

def Row.item (r : Row) (n : ℕ) :=
  let j := n/r.d
  r.get j + (if point j = 1 then r.plus else r.minus)*rep

def pack (n : ℕ) : List Row → ℕ
  | [] => 0
  | r::rs => r.item n + pack n rs

def tailCost (n : ℕ) : ℕ :=
  (if 4500≤n then 253000000 else 0) +
  (if 15600≤n then 501000000 else 0) +
  (if 18900≤n then 196000000 else 0) +
  (if 27300≤n then 162000000 else 0) +
  (if 60000≤n then 14808000000 else 0)

def allows (n j : ℕ) : ℕ :=
  if n=3 ∧ (j=5 ∨ j=8) then 100000000 else 0

def passes (L : List Row) (b n : ℕ) : Bool :=
  let v := pack n L
  let u := b+tailCost n
  (List.range 9).all fun j => decide (pick v j ≤ u + allows n j)

theorem col_le (i : ℕ) : col i < 9 := by unfold col;split <;> omega

end A211384Band18
#print axioms A211384Band18.col_le
