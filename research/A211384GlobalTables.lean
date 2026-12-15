import A211384GreedySmoothTower

/-!
# Small odd parts whose terms are coprime to six

For an odd 71-smooth m with gcd(a(m),6)=1, the only possibility above
five million is a pure power of 59. Every attempt to leave the list
below either forces a forbidden divisor, or passes through 59^4.
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

def primes71 : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]

def states71 : List ℕ :=
  [1,5,7,13,17,19,23,25,29,31,35,37,41,43,47,53,59,61,65,67,85,91,155,161,
    169,221,265,295,325,329,361,413,481,529,589,611,713,793,841,899,1081,1147,
    1159,1271,1273,1325,1363,1369,1763,1891,1927,2077,2209,2257,2773,2809,3481,
    3551,4087,6859,17405,24187,24367,24389,24863,28717,42439,50653,64061,69967,
    103823,205379,459553,1349699,3010867]

def blocks71 : List ℕ :=
  [3,11,49,71,95,115,119,125,133,145,175,185,203,205,215,217,235,247,259,287,
    289,299,301,305,323,335,371,377,391,403,425,427,437,455,469,493,527,533,551,
    559,629,667,689,697,703,731,767,775,779,799,817,845,851,871,893,901,943,961,
    989,1003,1007,1037,1073,1105,1121,1139,1183,1189,1219,1247,1333,1357,1403,1457,
    1475,1517,1537,1541,1591,1643,1681,1711,1739,1769,1829,1849,1943,1961,2021,
    2065,2173,2183,2197,2279,2419,2479,2491,2501,2537,2623,2747,2867,2873,2881,
    3127,3149,3233,3599,3703,3721,3953,4277,4489,6253,7567,7943,10309,11191,12167,
    14045,15463,16399,17797,19411,22021,26071,29341,35929,39463,39527,50807,77653,
    83509,90569,126697,130321,130331,148877,163607,188203,707281,1026895,1437653,
    1570243,1874161,4879681]

theorem primes_ok71 : ∀ i : Fin 72, i.val.Prime → ¬2∣i.val → i.val∈primes71 :=
  by decide +kernel

theorem closes71 : closed primes71 states71 (59^4::blocks71)=true := by decide +kernel

theorem checks71 : checks 1 6 blocks71=true := by decide +kernel

theorem small71 : (states71.all fun d => d<5000000)=true := by decide +kernel

theorem forced71 : (primes71.all fun p =>
    p==59 || blocks71.any fun d => 59^4*p%d==0)=true := by decide +kernel

end A211384GreedyTable.Fifth
