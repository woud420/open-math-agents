import A211384Track21Compare

/-!
# Comparisons at scale 7 using earlier verified terms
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

theorem range_7 (hl : 5000000≤7*y) (hu : y≤5000000) :
    a y^2<a (7*y) := by
  by_cases h897000 : y≤897000
  · exact beyond_square (m:=5000000)
      (ds:=[5000000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      h897000 (by omega)
  by_cases h1131000 : y≤1131000
  · exact beyond_square (m:=6279000)
      (ds:=[3139500,2093000,1255800,897000,273000,483000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      h1131000 (by omega)
  by_cases h1269000 : y≤1269000
  · exact beyond_square (m:=7917000)
      (ds:=[3958500,2639000,1583400,273000,1131000,609000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      h1269000 (by omega)
  by_cases h1710000 : y≤1710000
  · exact beyond_square (m:=8883000)
      (ds:=[4441500,2961000,1269000,1776600,189000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      h1710000 (by omega)
  by_cases h1980000 : y≤1980000
  · exact beyond_square (m:=11970000)
      (ds:=[3990000,2992500,2394000,1710000,630000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      h1980000 (by omega)
  by_cases h2691000 : y≤2691000
  · exact beyond_square (m:=13860000)
      (ds:=[4620000,3465000,2772000,1980000,1260000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      h2691000 (by omega)
  by_cases h3097000 : y≤3097000
  · exact beyond_square (m:=18837000)
      (ds:=[3139500,2691000,1449000,819000,2354625,1255800,
        753480,2093000,1883700])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      h3097000 (by omega)
  by_cases h3355000 : y≤3355000
  · exact beyond_square (m:=21677040)
      (ds:=[2408560,1970640,2167704,942480,1275120,1548360,
        1354815,1445136,1806420,619344,1032240])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      h3355000 (by omega)
  by_cases h4290000 : y≤4290000
  · exact beyond_square (m:=23483460)
      (ds:=[2348346,2134860,1806420,1381380,1956955,1021020,
        1677390,1565564,1118260,670956])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      h4290000 (by omega)
  exact beyond_square (m:=30030000)
      (ds:=[4290000,3003000,2730000,2310000,2502500,1201200,
        1876875,2002000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      hu (by omega)

end A211384Track20
#print axioms A211384Track20.range_7
