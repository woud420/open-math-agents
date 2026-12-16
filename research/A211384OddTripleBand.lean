import A211384OddTripleLines
import A211384EdgeThreePrimes

/-!
# A prime in the interval from 10p/7 to 40p/21
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

theorem select (hp : 11≤p) :
    ∃ x, x.Prime ∧ 10*p<7*x ∧ 21*x≤40*p := by
  by_cases h13 : p≤13
  · exact ⟨19,by norm_num,by omega,by omega⟩
  by_cases h16 : p≤16
  · exact ⟨23,by norm_num,by omega,by omega⟩
  by_cases h21 : p≤21
  · exact ⟨31,by norm_num,by omega,by omega⟩
  by_cases h28 : p≤28
  · exact ⟨41,by norm_num,by omega,by omega⟩
  by_cases h37 : p≤37
  · exact ⟨53,by norm_num,by omega,by omega⟩
  by_cases h49 : p≤49
  · exact ⟨71,by norm_num,by omega,by omega⟩
  by_cases h62 : p≤62
  · exact ⟨89,by norm_num,by omega,by omega⟩
  by_cases h79 : p≤79
  · exact ⟨113,by norm_num,by omega,by omega⟩
  by_cases h105 : p≤105
  · exact ⟨151,by norm_num,by omega,by omega⟩
  by_cases h139 : p≤139
  · exact ⟨199,by norm_num,by omega,by omega⟩
  by_cases h184 : p≤184
  · exact ⟨263,by norm_num,by omega,by omega⟩
  by_cases h244 : p≤244
  · exact ⟨349,by norm_num,by omega,by omega⟩
  by_cases h324 : p≤324
  · exact ⟨463,by norm_num,by omega,by omega⟩
  by_cases h433 : p≤433
  · exact ⟨619,by norm_num,by omega,by omega⟩
  by_cases h576 : p≤576
  · exact ⟨823,by norm_num,by omega,by omega⟩
  by_cases h767 : p≤767
  · exact ⟨1097,by norm_num,by omega,by omega⟩
  by_cases h1021 : p≤1021
  · exact ⟨1459,by norm_num,by omega,by omega⟩
  by_cases h1353 : p≤1353
  · exact ⟨1933,by norm_num,by omega,by omega⟩
  by_cases h1805 : p≤1805
  · exact ⟨2579,by norm_num,by omega,by omega⟩
  by_cases h2403 : p≤2403
  · exact ⟨3433,by norm_num,by omega,by omega⟩
  by_cases h3196 : p≤3196
  · exact ⟨4567,by norm_num,by omega,by omega⟩
  by_cases h4262 : p≤4262
  · exact ⟨6089,by norm_num,by omega,by omega⟩
  by_cases h5681 : p≤5681
  · exact ⟨8117,by norm_num,by omega,by omega⟩
  by_cases h7559 : p≤7559
  · exact ⟨10799,by norm_num,by omega,by omega⟩
  by_cases h10072 : p≤10072
  · exact ⟨14389,by norm_num,by omega,by omega⟩
  by_cases h13428 : p≤13428
  · exact ⟨19183,by norm_num,by omega,by omega⟩
  by_cases h17905 : p≤17905
  · exact ⟨25579,by norm_num,by omega,by omega⟩
  by_cases h23842 : p≤23842
  · exact ⟨34061,by norm_num,by omega,by omega⟩
  by_cases h31789 : p≤31789
  · exact ⟨45413,by norm_num,by omega,by omega⟩
  by_cases h42377 : p≤42377
  · exact ⟨60539,by norm_num,by omega,by omega⟩
  by_cases h56499 : p≤56499
  · exact ⟨80713,by norm_num,by omega,by omega⟩
  by_cases h75326 : p≤75326
  · exact ⟨107609,by norm_num,by omega,by omega⟩
  by_cases h100433 : p≤100433
  · exact ⟨143477,by norm_num,by omega,by omega⟩
  by_cases h133909 : p≤133909
  · exact ⟨191299,by norm_num,by omega,by omega⟩
  by_cases h178537 : p≤178537
  · exact ⟨255053,by norm_num,by omega,by omega⟩
  by_cases h238044 : p≤238044
  · exact ⟨340063,by norm_num,by omega,by omega⟩
  by_cases h317365 : p≤317365
  · exact ⟨453379,by norm_num,by omega,by omega⟩
  by_cases h423136 : p≤423136
  · exact ⟨604481,by norm_num,by omega,by omega⟩
  by_cases h564176 : p≤564176
  · exact ⟨805967,by norm_num,by omega,by omega⟩
  by_cases h752231 : p≤752231
  · exact ⟨1074617,by norm_num,by omega,by omega⟩
  by_cases h1002969 : p≤1002969
  · exact ⟨1432813,by norm_num,by omega,by omega⟩
  by_cases h1337291 : p≤1337291
  · exact ⟨1910417,by norm_num,by omega,by omega⟩
  by_cases h1783047 : p≤1783047
  · exact ⟨2547211,by norm_num,by omega,by omega⟩
  obtain ⟨s,t,u,hs,_,_,ha,hb,hc,hd⟩ := A211384EdgeBertrand.three
    (show 2250000≤10*p/7 by omega)
  exact ⟨s,hs,by omega,by omega⟩

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.select
