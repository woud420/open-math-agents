import A211384Track21Compare

/-!
# Comparisons at scale 3 using earlier verified terms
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

theorem range_3 (hz : 2≤z) (hf : 3*z≤y)
    (hl : 5000000≤3*y) (hu : y≤5000000) :
    mult 3 z< mult 3 y := by
  by_cases h2093000 : y≤2093000
  · exact beyond_compare (m:=5000000) (t:=697666) (C:=2^721)
      (ds:=[5000000])
      (xs:=[216069,510509,698000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h2093000 (by omega)
  by_cases h2639000 : y≤2639000
  · exact beyond_compare (m:=6279000) (t:=879666) (C:=2^843)
      (ds:=[3139500,2093000,1255800,897000,273000,483000])
      (xs:=[272649,740739,880000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h2639000 (by omega)
  by_cases h2961000 : y≤2961000
  · exact beyond_compare (m:=7917000) (t:=987000) (C:=2^989)
      (ds:=[3958500,2639000,1583400,273000,1131000,609000])
      (xs:=[386749,970500,987000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h2961000 (by omega)
  by_cases h3990000 : y≤3990000
  · exact beyond_compare (m:=8883000) (t:=1330000) (C:=2^912)
      (ds:=[4441500,2961000,1269000,1776600,189000])
      (xs:=[340339,795339,1170000,1330000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h3990000 (by omega)
  by_cases h4620000 : y≤4620000
  · exact beyond_compare (m:=11970000) (t:=1540000) (C:=2^1037)
      (ds:=[3990000,2992500,2394000,1710000,630000])
      (xs:=[444079,1043000,1531500,1540000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h4620000 (by omega)
  exact beyond_compare (m:=13860000) (t:=1666666) (C:=2^1291)
      (ds:=[4620000,3465000,2772000,1980000,1260000])
      (xs:=[648549,1563000,1666500,1666666])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) hu (by omega)

end A211384Track20
#print axioms A211384Track20.range_3
