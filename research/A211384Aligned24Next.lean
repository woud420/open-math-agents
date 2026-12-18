import A211384Aligned24Residue

/-!
# Sieve two scales simultaneously before transferring the index
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

theorem force_509 (h : Aligned n p q 508 V) (he : V=a 508) :
    100843080∣(508+1)*(p-1) := by
  let u := (508+1)*(p-1)
  have hu : a u+a 508=a (u+508) := (h.saturated_interval he).1
  have hd : 1551432∣u := h.six_interval (by decide)
  have h₀ := table_residue hu hd (by decide : 508<520) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide)
  have h₁ := table_residue hu hd (by decide : 508<540) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide)
  have h₂ : 520∣u := by omega
  exact Nat.lcm_dvd hd h₂

theorem descend_509 (h : Aligned n p q 508 V) (he : V=a 508) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (508+1)*(p-1)
  change a u+a 508=a (u+508) at hu
  have hd : 100843080∣u := h.force_509 he
  have hd : 705901560∣u := (by decide +kernel : Gain 100843080 508 546 794040).sound hd hu
  have hd : 45177699840∣u := (by decide +kernel : Gain 705901560 508 512 1386840).sound hd hu
  have hw1 := (by decide +kernel : Restrict 45177699840 508 455).sound hd hu
  have hd : 1039087096320∣u := (by decide +kernel : Gain 45177699840 455 460 2218944).sound hd hw1
  have hd : 19742654830080∣u := (by decide +kernel : Gain 1039087096320 508 532 2458470).sound hd hu
  have hc : Checks 19742654830080 508
      [455,437,390,380,368,336,312,299,273,260,240,210,192,168,152,140,138,130,120,105,91,78,76,64,56,52,42,38,35,28,21,19,16,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu


theorem descend_557 (h : Aligned n p q 556 V) (he : V=a 556) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (556+1)*(p-1)
  change a u+a 556=a (u+556) at hu
  have hd : 1858152∣u := h.six_interval (by decide)
  have hd : 44595648∣u := (by decide +kernel : Gain 1858152 556 576 1858152).sound hd hu
  have hd : 1560847680∣u := (by decide +kernel : Gain 44595648 556 560 320832).sound hd hu
  have hd : 14047629120∣u := (by decide +kernel : Gain 1560847680 556 567 2245824).sound hd hu
  have hw1 := (by decide +kernel : Restrict 14047629120 556 540).sound hd hu
  have hw2 := (by decide +kernel : Restrict 14047629120 540 504).sound hd hw1
  have hd : 3554050167360∣u := (by decide +kernel : Gain 14047629120 504 506 2101680).sound hd hw2
  have hc : Checks 3554050167360 556
      [528,480,448,414,378,368,324,308,276,264,240,210,192,162,140,135,126,108,96,80,77,63,56,54,44,40,35,27,18,16,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu


theorem descend_641 (h : Aligned n p q 640 V) (he : V=a 640) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (640+1)*(p-1)
  change a u+a 640=a (u+640) at hu
  have hd : 2461440∣u := h.six_interval (by decide)
  have hd : 159993600∣u := (by decide +kernel : Gain 2461440 640 650 2461440).sound hd hu
  have hd : 4319827200∣u := (by decide +kernel : Gain 159993600 640 648 2499900).sound hd hu
  have hd : 695492179200∣u := (by decide +kernel : Gain 4319827200 640 644 2246400).sound hd hu
  have hc : Checks 695492179200 640
      [598,552,520,468,448,414,378,368,324,300,270,256,230,200,180,156,140,135,126,108,96,78,72,63,56,52,42,36,27,18,16,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu


theorem descend_937 (h : Aligned n p q 936 V) (he : V=a 936) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (936+1)*(p-1)
  change a u+a 936=a (u+936) at hu
  have hd : 1754064∣u := hb
  have hd : 184176720∣u := (by decide +kernel : Gain 1754064 936 945 1754064).sound hd hu
  have hd : 3131004240∣u := (by decide +kernel : Gain 184176720 936 952 196560).sound hd hu
  have hd : 165943224720∣u := (by decide +kernel : Gain 3131004240 936 954 1705340).sound hd hu
  have hc : Checks 165943224720 936
      [884,816,780,742,702,663,630,595,560,520,468,442,408,378,371,336,312,306,273,260,238,204,180,156,140,135,126,106,102,80,78,72,63,56,51,39,34,26,18,16,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu


theorem descend_941 (h : Aligned n p q 940 V) (he : V=a 940) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (940+1)*(p-1)
  change a u+a 940=a (u+940) at hu
  have hd : 5307240∣u := h.six_interval (by decide)
  have hd : 334356120∣u := (by decide +kernel : Gain 5307240 940 945 1326810).sound hd hu
  have hd : 2340492840∣u := (by decide +kernel : Gain 334356120 940 980 2371320).sound hd hu
  have hw1 := (by decide +kernel : Restrict 2340492840 940 882).sound hd hu
  have hd : 517248917640∣u := (by decide +kernel : Gain 2340492840 882 884 2489886).sound hd hw1
  have hc : Checks 517248917640 940
      [882,819,780,756,714,680,658,630,595,564,520,468,442,408,378,376,351,312,294,270,255,234,204,180,156,140,135,126,108,94,78,72,63,56,51,39,34,26,18,17,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.force_509
#print axioms A211384Reflect19.Aligned.descend_509
#print axioms A211384Reflect19.Aligned.descend_557
#print axioms A211384Reflect19.Aligned.descend_641
#print axioms A211384Reflect19.Aligned.descend_937
#print axioms A211384Reflect19.Aligned.descend_941
