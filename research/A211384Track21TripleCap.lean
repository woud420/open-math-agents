import A211384Track21TripleFloor

/-!
# A uniform upper bound on the entire prefix
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


set_option exponentiation.threshold 5000 in
theorem cap_five_million : a 5000000≤2^2378 := by
  rw [←readTerm_eq (by decide) (by decide) (by decide +kernel)]
  decide +kernel

set_option exponentiation.threshold 5000 in
theorem cap_five_large : a 5000000≤2^3568 := by
  rw [←readTerm_eq (by decide) (by decide) (by decide +kernel)]
  decide +kernel

end A211384Track20
#print axioms A211384Track20.cap_five_million
#print axioms A211384Track20.cap_five_large
