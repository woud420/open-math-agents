import A211384Track20FirstOuter

/-!
# Comparing every scale 5 row through 1000000 with its earlier values
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
set_option maxHeartbeats 650000000 in
theorem extended_row_5 (hz : 10990≤z) (hl : 5*z≤y) (hy : y≤1000000) :
    mult 5 z≤ mult 5 y :=
  compareOuter_sound (xs:=[
    (25626, [85499, 144899, 339149, 1000000]),
    (56745, [178199, 326039, 792959, 1000000]),
    (119690, [457709, 937649, 1000000]),
    (200000, [1000000])])
    (by decide +kernel) (show 10990≤z from hz) hl hy (by omega)

end A211384Track20
#print axioms A211384Track20.extended_row_5
