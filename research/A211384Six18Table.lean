import A211384Band18Cost

/-!
# Six tail bounds on the finer grid for the interval from m to 6m/5
-/
namespace A211384Six18
open A211384Band18

def tailCost (n : ℕ) : ℕ :=
  (if 33150≤n then 430000000 else 0) +
  (if 184350≤n then 594000000 else 0) +
  (if 223950≤n then 106000000 else 0) +
  (if 285150≤n then 195000000 else 0) +
  (if 522750≤n then 179000000 else 0) +
  (if 1350000≤n then 18260000000 else 0)

def allows (n j : ℕ) : ℕ :=
  if 15≤n ∧ n<18 ∧ (j=5 ∨ j=8) then 100000000 else 0

def passes (L : List Row) (b n : ℕ) : Bool :=
  let v := pack n L
  let u := b+tailCost n
  (List.range 9).all fun j => decide (pick v j ≤ u + allows n j)

end A211384Six18
