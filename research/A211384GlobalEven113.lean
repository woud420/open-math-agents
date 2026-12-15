import A211384GreedySmoothTower

/-!
# Finite sets of divisibility obstructions at the 113-smooth threshold
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

def allPrimes113 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113]

theorem allPrime113 : ∀ i : Fin 114, i.val.Prime → i.val∈allPrimes113 := by decide +kernel

theorem extra35 : (readTerm 4121204)≠0 ∧ 5∣readTerm 4121204 := by decide +kernel

def evenStates4 : List ℕ :=
  [1,2,3,4,6,7,12,14,17,19,29,34,37,38,58,67,76,79,83,87,89,101,109,166,
    174,202,259,267,332,404,581,703,763,1073,1162,1501,1853,2479,6767,7303,7387,
    8383,9701,10201,16766,20402,33532]

def evenCuts4 : List ℕ :=
  [5,8,9,11,13,21,23,28,31,41,43,47,49,51,53,57,59,61,68,71,73,74,97,103,
    107,111,113,116,119,133,134,158,178,201,203,218,237,249,289,303,323,327,361,
    469,493,551,553,623,629,707,841,1139,1273,1343,1369,1411,1513,1577,1691,1717,
    1919,1943,2071,2291,2407,2581,2923,2929,3071,3161,3293,3737,4033,4489,5293,
    5561,5963,6241,6557,6889,7031,7921,7979,8611,8989,9047,11009,11881,40804]

theorem evenRead4 : checks 4 35 evenCuts4=true := by decide +kernel

theorem evenSmall4 : (evenStates4.all fun d => 4*d<5000000)=true := by decide +kernel

theorem evenClosed4 : closed allPrimes113 evenStates4 (1030301::683467::846683::evenCuts4)=true :=
  by decide +kernel

#print axioms evenRead4
#print axioms evenClosed4

def evenStates6 : List ℕ :=
  [1,2,4,7,8,11,29,31,53,58,89,109,116,178,583,623,763,4717]

def evenCuts6 : List ℕ :=
  [3,5,13,14,16,17,19,22,23,37,41,43,47,49,59,61,62,67,71,73,77,79,83,97,
    101,103,106,107,113,121,203,217,218,232,319,341,356,371,841,899,961,979,
    1199,1537,1643,2581,2759,2809,3161,3379,5777,7921,9701,11881]

theorem evenRead6 : checks 6 35 evenCuts6=true := by decide +kernel

theorem evenSmall6 : (evenStates6.all fun d => 6*d<5000000)=true := by decide +kernel

theorem evenClosed6 : closed allPrimes113 evenStates6 evenCuts6=true :=
  by decide +kernel

#print axioms evenRead6
#print axioms evenClosed6

def small59 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,71,73,79,83,89,97,
    101,103,107,113]

theorem smallPrime59 : ∀ i : Fin 114, i.val.Prime → i.val≠67 → i.val≠109 → i.val∈small59 :=
  by decide +kernel

def evenStates59 : List ℕ :=
  [1,2,3,4,6,8,9,12,13,16,17,19,27,29,31,34,38,39,53,57,58,68,79,83,93,
    107,116,117,158,159,166,232,279,289,321,351,403,464,477,527,578,689,961,963,
    1156,1343,1391,1411,1643,2033,2067,2449,2686,2822,2889,4173,4187,4399,6201,
    8881,12519,21359,37557,41633,75919,129797]

def evenCuts59 : List ℕ :=
  [5,7,11,18,23,24,26,32,37,41,43,47,51,59,61,62,71,73,76,81,87,89,97,101,
    103,106,113,114,136,169,171,214,221,237,247,249,316,323,332,361,377,493,551,
    589,837,841,899,901,1007,1027,1079,1209,1431,1501,1537,1577,1819,2291,2407,
    2573,2809,2883,3103,3317,4913,4929,5671,6099,6241,6557,6889,8453,8959,11449,
    12493,16337,22831,23987,29791,50933]

theorem evenRead59 : checks 6 1547 evenCuts59=true := by decide +kernel

theorem evenSmall59 : (evenStates59.all fun d => 6*d<5000000)=true := by decide +kernel

theorem evenClosed59 : closed small59 evenStates59 evenCuts59=true :=
  by decide +kernel

#print axioms evenRead59
#print axioms evenClosed59

end A211384GreedyTable.Fifth
