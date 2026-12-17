import A211384AP19Data

/-!
# Six upper bounds for the weighted prime count
-/
namespace A211384AP19
open A211384Band18 (pick)

def tailCost (n : ℕ) : ℕ :=
  (if 14500≤n then 523000000 else 0) +
  (if 93500≤n then 287000000 else 0) +
  (if 102000≤n then 437000000 else 0) +
  (if 196500≤n then 38000000 else 0) +
  (if 357000≤n then 127000000 else 0) +
  (if 390000≤n then 17112000000 else 0)

def allows (n j : ℕ) : ℕ :=
  if 5≤n ∧ n<6 ∧ (j=5 ∨ j=8) then 100000000 else 0

def passes (L : List Row) (b n : ℕ) : Bool :=
  let v := pack n L
  let u := b+tailCost n
  (List.range 9).all fun j => decide (pick v j ≤ u + allows n j)

def test (n : ℕ) := passes data shift n
end A211384AP19
