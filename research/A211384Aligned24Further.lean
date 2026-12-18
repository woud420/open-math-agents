import A211384Aligned24Transfer

/-!
# Eight further descents from saturated cofactor widths
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

theorem descend_541 (h : Aligned n p q 540 V) (he : V=a 540) : Earlier n := by
  have hs : Shifts 584280 540
      [(560,292140,1),(550,2044980,1),(555,1460700,1)] 16646137200 := by decide +kernel
  have hc : Checks 16646137200 540
      [504,450,432,396,378,370,330,308,280,264,240,210,198,175,148,140,135,126,108,99,80,77,63,56,54,44,40,35,27,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_601 (h : Aligned n p q 600 V) (he : V=a 600) : Earlier n := by
  have hs : Shifts 721200 600
      [(700,360600,1),(720,721200,1),(648,360600,1),(750,360600,1),(624,360600,1)] 8859942000 := by decide +kernel
  have hc : Checks 8859942000 600
      [560,520,468,450,432,390,378,375,350,312,300,270,260,240,210,195,168,144,140,135,126,108,100,80,78,72,63,56,52,42,36,27,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_613 (h : Aligned n p q 612 V) (he : V=a 612) : Earlier n := by
  have hs : Shifts 750312 612
      [(630,375156,1),(640,1875780,1),(616,375156,1)] 4621921920 := by decide +kernel
  have hc : Checks 4621921920 612
      [576,528,476,448,420,384,374,340,308,280,264,240,210,192,165,140,136,126,110,99,80,77,63,56,51,40,35,28,21,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_661 (h : Aligned n p q 660 V) (he : V=a 660) : Earlier n := by
  have hs : Shifts 872520 660
      [(672,436260,1),(720,436260,1),(864,872520,1),(700,436260,1),(750,1308780,1)] 5496876000 := by decide +kernel
  have hc : Checks 5496876000 660
      [630,594,560,525,480,450,432,396,378,375,350,315,288,264,240,210,198,175,150,140,135,126,108,96,80,77,63,56,54,44,40,35,27,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_733 (h : Aligned n p q 732 V) (he : V=a 732) : Earlier n := by
  have hs : Shifts 1073112 732
      [(976,1073112,1),(735,2146224,1),(1008,1073112,1),(792,2146224,1),(810,2146224,1)] 156169989360 := by decide +kernel
  have hc : Checks 156169989360 732
      [693,660,630,594,560,528,488,462,440,392,378,366,324,305,280,264,240,210,196,165,140,135,126,108,98,80,77,63,56,54,44,40,35,27,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_751 (h : Aligned n p q 750 V) (he : V=a 750) : Earlier n := by
  have hs : Shifts 1126500 750
      [(780,563250,1),(1000,563250,1),(840,2253000,1),(825,2253000,1),(765,2253000,1)] 115017903000 := by decide +kernel
  have hc : Checks 115017903000 750
      [714,680,660,630,595,561,520,468,442,408,385,374,340,308,280,264,250,220,198,175,150,140,136,126,110,99,78,72,63,56,51,39,34,26,18,17,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_769 (h : Aligned n p q 768 V) (he : V=a 768) : Earlier n := by
  have hs : Shifts 1181184 768
      [(784,590592,1),(840,590592,1),(792,590592,1),(864,590592,1),(798,590592,1),(950,590592,1),(780,1771776,1)] 35382278131200 := by decide +kernel
  have hc : Checks 176911390656000 768
      [715,684,660,630,594,560,520,468,448,416,378,375,342,308,280,264,240,210,192,165,140,135,126,108,95,78,72,63,56,52,42,36,27,18,16,14] := by decide +kernel
  have ht : Shift 35382278131200 715 750 1771776 1 := by decide +kernel
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  have hd := hs.sound hb hu
  have hh : a 768≤2*a 715 := by
    rw [←table_eq 768 (by decide) (by decide),←table_eq 715 (by decide) (by decide)]
    decide +kernel
  have hv := narrow hu (by decide : 715<768)
    (dvd_trans (by decide : 715∣35382278131200) hd) hh
  have hz : 176911390656000∣(768+1)*(p-1) := Nat.lcm_dvd hd (ht.sound hd hv)
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hz hu


theorem descend_829 (h : Aligned n p q 828 V) (he : V=a 828) : Earlier n := by
  have hs : Shifts 1372824 828
      [(840,686412,1),(855,1372824,1),(864,1372824,1),(882,2059236,1),(1344,2059236,1),(1152,1372824,1)] 306743794560 := by decide +kernel
  have hc : Checks 3374181740160 828
      [770,735,690,660,630,594,552,528,480,448,414,378,368,330,308,276,264,240,210,192,165,140,135,126,108,95,80,77,63,56,54,44,38,33,22,18,16,14] := by decide +kernel
  have ht : Shift 306743794560 784 792 1372824 1 := by decide +kernel
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  have hd := hs.sound hb hu
  have hh : a 828≤2*a 784 := by
    rw [←table_eq 828 (by decide) (by decide),←table_eq 784 (by decide) (by decide)]
    decide +kernel
  have hv := narrow hu (by decide : 784<828)
    (dvd_trans (by decide : 784∣306743794560) hd) hh
  have hz : 3374181740160∣(828+1)*(p-1) := Nat.lcm_dvd hd (ht.sound hd hv)
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hz hu

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.descend_541
#print axioms A211384Reflect19.Aligned.descend_601
#print axioms A211384Reflect19.Aligned.descend_613
#print axioms A211384Reflect19.Aligned.descend_661
#print axioms A211384Reflect19.Aligned.descend_733
#print axioms A211384Reflect19.Aligned.descend_751
#print axioms A211384Reflect19.Aligned.descend_769
#print axioms A211384Reflect19.Aligned.descend_829
