import A211384Aligned24Sieve

/-!
# Eliminating the next two surviving cofactors
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

private theorem two_gap (h : Aligned n p q l V) : 2∣q-p := by
  have hp := h.left.eq_two_or_odd.resolve_left (by have := h.odd;omega)
  have hq := h.right.eq_two_or_odd.resolve_left (by have := h.odd;have := h.order;omega)
  omega

theorem force_607 (h : Aligned n p q 606 V) (he : V=a 606) :
    10299576∣(606+1)*(p-1) := by
  have hd : 1471368∣(606+1)*(p-1) :=
    (by decide +kernel : Gain 735684 606 808 735684).sound (h.saturated_interval he).2.2.1
      (h.saturated_interval he).1
  have hf : 4∣q-p := by
    rw [h.cofactor.1,←mul_assoc] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<607*606) hd
  have hc : sieve 606 4 1330 7 [912,1064,1414,1680,1995,2020,3535,3838] := by decide +kernel
  rw [h.cofactor.1,←mul_assoc]
  exact Nat.mul_dvd_mul_left (607*606) (hc.sound h he hf ((by decide : 1330≤2200).trans_lt h.limits.1))

theorem force_643 (h : Aligned n p q 642 V) (he : V=a 642) :
    8256120∣(642+1)*(p-1) := by
  have hc : sieve 642 2 2040 10 [816,1224,1440,1530,1605,1712,2040,2720] := by decide +kernel
  rw [h.cofactor.1,←mul_assoc]
  exact Nat.mul_dvd_mul_left (643*642) (hc.sound h he h.two_gap ((by decide : 2040≤2200).trans_lt h.limits.1))

theorem descend_607 (h : Aligned n p q 606 V) (he : V=a 606) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (606+1)*(p-1)
  change a u+a 606=a (u+606) at hu
  have hd : 10299576∣u := h.force_607 he
  have hd : 782767776∣u := (by decide +kernel : Gain 10299576 606 608 101976).sound hd hu
  have hd : 11741516640∣u := (by decide +kernel : Gain 782767776 606 630 1289568).sound hd hu
  have hw1 := (by decide +kernel : Restrict 11741516640 606 570).sound hd hu
  have hw2 := (by decide +kernel : Restrict 11741516640 570 532).sound hd hw1
  have hw3 := (by decide +kernel : Restrict 11741516640 532 504).sound hd hw2
  have hd : 2970603709920∣u := (by decide +kernel : Gain 11741516640 504 506 2417940).sound hd hw3
  have hc : Checks 2970603709920 606
      [570,528,480,456,437,396,380,368,330,308,276,264,240,210,198,176,152,140,138,132,120,105,90,80,77,63,56,55,45,38,33,22,18,16,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu


theorem descend_643 (h : Aligned n p q 642 V) (he : V=a 642) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (642+1)*(p-1)
  change a u+a 642=a (u+642) at hu
  have hd : 8256120∣u := h.force_643 he
  have hd : 90817320∣u := (by decide +kernel : Gain 8256120 642 660 2064030).sound hd hu
  have hd : 272451960∣u := (by decide +kernel : Gain 90817320 642 792 2270433).sound hd hu
  have hd : 4086779400∣u := (by decide +kernel : Gain 272451960 642 675 1651224).sound hd hu
  have hw1 := (by decide +kernel : Restrict 4086779400 642 594).sound hd hu
  have hd : 486326748600∣u := (by decide +kernel : Gain 4086779400 594 595 2121900).sound hd hw1
  have hd : 6322247731800∣u := (by decide +kernel : Gain 486326748600 642 650 2471700).sound hd hu
  have hc : Checks 6322247731800 642
      [594,561,520,468,442,408,378,374,340,308,280,264,252,220,198,175,150,140,135,126,107,99,78,72,63,56,51,39,34,26,18,17,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.force_607
#print axioms A211384Reflect19.Aligned.force_643
#print axioms A211384Reflect19.Aligned.descend_607
#print axioms A211384Reflect19.Aligned.descend_643
