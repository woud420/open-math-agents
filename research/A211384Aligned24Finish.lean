import A211384Aligned24Close

/-!
# Genuine descent throughout the first 1117 prime cofactor indices
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

theorem force_1039 (h : Aligned n p q 1038 V) (he : V=a 1038) :
    47453208∣(1038+1)*(p-1) := by
  have hd : 4313928∣(1038+1)*(p-1) :=
    (by decide +kernel : Gain 2156964 1038 1384 2156964).sound (h.saturated_interval he).2.2.1
      (h.saturated_interval he).1
  have hf : 4∣q-p := by
    rw [h.cofactor.1,←mul_assoc] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<1039*1038) hd
  obtain ⟨v,hv⟩ := hf
  have hm0 : v%1 ∈ pool0 := by simp [pool0,Nat.mod_one]
  have hm1 := layer1 h he hv hm0
  have hm2 := layer2 h he hv hm1
  have hm3 := layer3 h he hv hm2
  have hm4 := layer4 h he hv hm3
  have hm5 := layer5 h he hv hm4
  have hm6 := layer6 h he hv hm5
  have hm7 := layer7 h he hv hm6
  have hm8 := layer8 h he hv hm7
  have hm9 := layer9 h he hv hm8
  have hm10 := layer10 h he hv hm9
  have hm11 := layer11 h he hv hm10
  have hm12 := layer12 h he hv hm11
  have hm13 := layer13 h he hv hm12
  have hm14 := layer14 h he hv hm13
  have hm15 := layer15 h he hv hm14
  have hh : (pool15.all fun i => decide (11∣i))=true := by decide +kernel
  have h₀ : 11∣v%631449819000 := of_decide_eq_true (List.all_eq_true.mp hh _ hm15)
  have h₁ := (Nat.dvd_mod_iff (by decide : 11∣631449819000)).mp h₀
  rw [h.cofactor.1,hv,←mul_assoc,←mul_assoc]
  exact Nat.mul_dvd_mul_left 4313928 h₁


theorem descend_1039 (h : Aligned n p q 1038 V) (he : V=a 1038) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (1038+1)*(p-1)
  change a u+a 1038=a (u+1038) at hu
  have hd : 47453208∣u := h.force_1039 he
  have hd : 6168917040∣u := (by decide +kernel : Gain 47453208 1038 1040 45672).sound hd hu
  have hd : 215912096400∣u := (by decide +kernel : Gain 6168917040 1038 1050 1979120).sound hd hu
  have hw1 := (by decide +kernel : Restrict 215912096400 1038 975).sound hd hu
  have hd : 4965978217200∣u := (by decide +kernel : Gain 215912096400 975 1012 2400090).sound hd hw1
  have hc : Checks 4965978217200 1038
      [966,880,825,770,728,690,660,644,598,552,519,455,440,390,385,368,325,300,273,260,240,210,195,165,140,138,130,120,105,91,78,75,65,56,52,42,39,35,28,21,20,16,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu

theorem prime_range_1117 (h : Aligned n p q l V) (hm : ¬Earlier n)
    (hv : (V+1).Prime) : 1118≤l+1 := by
  rcases h.prime_survivor hv hm with ⟨hh,_⟩|hh
  · obtain rfl : l=1038 := by omega
    exact (hm (h.descend_1039 (h.prime_upper hv).2.2.1)).elim
  exact hh

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.force_1039
#print axioms A211384Reflect19.Aligned.descend_1039
#print axioms A211384Reflect19.Aligned.prime_range_1117
