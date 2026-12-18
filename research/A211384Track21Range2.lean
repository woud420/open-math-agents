import A211384Track21Compare

/-!
# Comparisons at scale 2 using earlier verified terms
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
open A211384Reflect19
variable {l V s : ℕ}

set_option exponentiation.threshold 3000
set_option maxHeartbeats 260000000

theorem range_2 (hz : 2≤z) (hf : 3*z≤y)
    (hl : 5000000≤2*y) (hu : y≤5000000) :
    mult 2 z< mult 2 y := by
  by_cases h3139500 : y≤3139500
  · exact beyond_compare (m:=5000000) (t:=1046500) (C:=2^417)
      (ds:=[5000000])
      (xs:=[111149,339149,561560,744974,836219,947309,1043459,1046500])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h3139500 (by omega)
  by_cases h3958500 : y≤3958500
  · exact beyond_compare (m:=6279000) (t:=1319500) (C:=2^511)
      (ds:=[3139500,2093000,1255800,897000,273000,483000])
      (xs:=[163019,468824,765764,1043459,1233179,1319500])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h3958500 (by omega)
  by_cases h4441500 : y≤4441500
  · exact beyond_compare (m:=7917000) (t:=1480500) (C:=2^654)
      (ds:=[3958500,2639000,1583400,273000,1131000,609000])
      (xs:=[266132,814505,1354500,1480500])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h4441500 (by omega)
  exact beyond_compare (m:=8883000) (t:=1666666) (C:=2^682)
      (ds:=[4441500,2961000,1269000,1776600,189000])
      (xs:=[275309,822359,1423500,1667000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) hu (by omega)

end A211384Track20
#print axioms A211384Track20.range_2
