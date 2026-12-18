import A211384Track21Compare

/-!
# Comparisons at scale 5 using earlier verified terms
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

theorem range_5 (hz : 2≤z) (hf : 5*z≤y)
    (hl : 5000000≤5*y) (hu : y≤5000000) :
    mult 5 z< mult 5 y := by
  by_cases h1256000 : y≤1256000
  · exact beyond_compare (m:=5000000) (t:=251200) (C:=2^1021)
      (ds:=[5000000])
      (xs:=[233141,251500])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h1256000 (by omega)
  by_cases h1583500 : y≤1583500
  · exact beyond_compare (m:=6279000) (t:=316700) (C:=2^1188)
      (ds:=[3139500,2093000,1255800,897000,273000,483000])
      (xs:=[317000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h1583500 (by omega)
  by_cases h1777000 : y≤1777000
  · exact beyond_compare (m:=7917000) (t:=355400) (C:=2^1362)
      (ds:=[3958500,2639000,1583400,273000,1131000,609000])
      (xs:=[355500])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h1777000 (by omega)
  by_cases h2394000 : y≤2394000
  · exact beyond_compare (m:=8883000) (t:=478800) (C:=2^1282)
      (ds:=[4441500,2961000,1269000,1776600,189000])
      (xs:=[380951,479000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h2394000 (by omega)
  by_cases h2772000 : y≤2772000
  · exact beyond_compare (m:=11970000) (t:=554400) (C:=2^1520)
      (ds:=[3990000,2992500,2394000,1710000,630000])
      (xs:=[554500])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h2772000 (by omega)
  by_cases h3767500 : y≤3767500
  · exact beyond_compare (m:=13860000) (t:=753500) (C:=2^1566)
      (ds:=[4620000,3465000,2772000,1980000,1260000])
      (xs:=[582500,753500])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h3767500 (by omega)
  by_cases h4335500 : y≤4335500
  · exact beyond_compare (m:=18837000) (t:=867100) (C:=2^1910)
      (ds:=[3139500,2691000,1449000,819000,2354625,1255800,
        753480,2093000,1883700])
      (xs:=[867500])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h4335500 (by omega)
  by_cases h4697000 : y≤4697000
  · exact beyond_compare (m:=21677040) (t:=939400) (C:=2^2073)
      (ds:=[2408560,1970640,2167704,942480,1275120,1548360,
        1354815,1445136,1806420,619344,1032240])
      (xs:=[939500])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) h4697000 (by omega)
  exact beyond_compare (m:=23483460) (t:=1000000) (C:=2^2139)
      (ds:=[2348346,2134860,1806420,1381380,1956955,1021020,
        1677390,1565564,1118260,670956])
      (xs:=[1000000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hz (by omega) hu (by omega)

end A211384Track20
#print axioms A211384Track20.range_5
