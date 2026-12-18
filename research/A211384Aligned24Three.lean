import A211384Aligned24Pair

/-!
# Three further descents using the residue sieve
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

private theorem eliminate {u d e f b R : ℕ}
    (hd : b∣u) (hp : ¬R∣u+k)
    (h0 : u%d+l<d) (h1 : u%e+l<e)
    (hf : 0<f) (h₀ : d∣b*f) (h₁ : e∣b*f) (h₂ : R∣b*f)
    (hc : ∀ j : Fin f, (¬R∣b*j.val+k) →
      (b*j.val)%d+l<d → (b*j.val)%e+l<e → j.val=0) :
    b*f∣u := by
  obtain ⟨v,rfl⟩ := hd
  have he : b*v ≡ b*(v%f) [MOD b*f] := by
    apply Nat.ModEq.mul_left'
    exact (Nat.mod_modEq v f).symm
  have hz : ¬R∣b*(v%f)+k := by
    intro h
    exact hp (Nat.modEq_zero_iff_dvd.mp (((he.of_dvd h₂).add_right k).trans
      (Nat.modEq_zero_iff_dvd.mpr h)))
  rw [show b*v%d=b*(v%f)%d from he.of_dvd h₀] at h0
  rw [show b*v%e=b*(v%f)%e from he.of_dvd h₁] at h1
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (hc ⟨_,Nat.mod_lt v hf⟩ hz h0 h1))

private theorem proof_773 {u : ℕ} (hd : 3580536∣u) (hp : ¬5∣u+773)
    (h0 : u%1930+772<1930) (h1 : u%2895+772<2895) :
    17902680∣u :=
  eliminate hd hp h0 h1 (by decide : 0<5) (by decide) (by decide) (by decide) (by decide +kernel)

theorem force_773 (h : Aligned n p q 772 V) (he : V=a 772) :
    590788440∣(772+1)*(p-1) := by
  let u := (772+1)*(p-1)
  have hu : a u+a 772=a (u+772) := (h.saturated_interval he).1
  have hd : 3580536∣u := h.six_interval (by decide)
  have hp : ¬5∣u+773 := h.no_small_residue (by decide) (by decide) (by decide)
  have h0 := (by decide +kernel : Residue 3580536 772 1930 1790268 1 1).sound hd hu
  have h1 := (by decide +kernel : Residue 3580536 772 2895 1790268 1 1).sound hd hu
  have hf := proof_773 hd hp h0 h1
  have ht := (by decide +kernel : Residue 17902680 772 792 2237835 1790268 1).sound hf hu
  exact Nat.lcm_dvd hf (by omega : 792∣u)

private theorem proof_857 {u : ℕ} (hd : 4401552∣u) (hp : ¬7∣u+857)
    (h0 : u%963+856<963) (h1 : u%882+856<882) :
    647028144∣u :=
  eliminate hd hp h0 h1 (by decide : 0<147) (by decide) (by decide) (by decide) (by decide +kernel)

theorem force_857 (h : Aligned n p q 856 V) (he : V=a 856) :
    647028144∣(856+1)*(p-1) := by
  let u := (856+1)*(p-1)
  have hu : a u+a 856=a (u+856) := (h.saturated_interval he).1
  have hd : 4401552∣u := h.six_interval (by decide)
  have hp : ¬7∣u+857 := h.no_small_residue (by decide) (by decide) (by decide)
  have h0 := (by decide +kernel : Residue 4401552 856 963 2200776 1 1).sound hd hu
  have h1 := (by decide +kernel : Residue 4401552 856 882 2200776 1467184 5136).sound hd hu
  exact proof_857 hd hp h0 h1

private theorem proof_1087 {u : ℕ} (hd : 4721928∣u) (hp : ¬5∣u+1087)
    (h0 : u%1100+1086<1100) (h1 : u%1320+1086<1320) :
    1298530200∣u :=
  eliminate hd hp h0 h1 (by decide : 0<275) (by decide) (by decide) (by decide) (by decide +kernel)

theorem force_1087 (h : Aligned n p q 1086 V) (he : V=a 1086) :
    1298530200∣(1086+1)*(p-1) := by
  let u := (1086+1)*(p-1)
  have hu : a u+a 1086=a (u+1086) := (h.saturated_interval he).1
  have hd : 2360964∣u := (h.saturated_interval he).2.2.1
  have hd : 4721928∣u := (by decide +kernel : Gain 2360964 1086 1448 2360964).sound hd hu
  have hp : ¬5∣u+1087 := h.no_small_residue (by decide) (by decide) (by decide)
  have h0 := (by decide +kernel : Residue 4721928 1086 1100 2360964 1573976 1).sound hd hu
  have h1 := (by decide +kernel : Residue 4721928 1086 1320 2360964 1 1).sound hd hu
  exact proof_1087 hd hp h0 h1

theorem descend_773 (h : Aligned n p q 772 V) (he : V=a 772) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (772+1)*(p-1)
  change a u+a 772=a (u+772) at hu
  have hd : 590788440∣u := h.force_773 he
  have hd : 91572208200∣u := (by decide +kernel : Gain 590788440 772 775 764280).sound hd hu
  have hw1 := (by decide +kernel : Restrict 91572208200 772 744).sound hd hu
  have hd : 1923016372200∣u := (by decide +kernel : Gain 91572208200 744 756 2396300).sound hd hw1
  have hd : 26922229210800∣u := (by decide +kernel : Gain 1923016372200 772 784 2434950).sound hd hu
  have hc : Checks 26922229210800 772
      [735,693,660,630,594,558,525,490,450,432,392,378,372,330,308,279,264,240,210,193,165,140,135,126,108,98,80,77,63,56,54,44,40,35,27,18,16,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu


theorem descend_857 (h : Aligned n p q 856 V) (he : V=a 856) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (856+1)*(p-1)
  change a u+a 856=a (u+856) at hu
  have hd : 647028144∣u := h.force_857 he
  have hw1 := (by decide +kernel : Restrict 647028144 856 784).sound hd hu
  have hd : 32351407200∣u := (by decide +kernel : Gain 647028144 784 800 754992).sound hd hw1
  have hw2 := (by decide +kernel : Restrict 32351407200 856 784).sound hd hu
  have hw3 := (by decide +kernel : Restrict 32351407200 784 749).sound hd hw2
  have hw4 := (by decide +kernel : Restrict 32351407200 749 720).sound hd hw3
  have hw5 := (by decide +kernel : Restrict 32351407200 720 700).sound hd hw4
  have hw6 := (by decide +kernel : Restrict 32351407200 700 672).sound hd hw5
  have hw7 := (by decide +kernel : Restrict 32351407200 672 630).sound hd hw6
  have hw8 := (by decide +kernel : Restrict 32351407200 630 600).sound hd hw7
  have hw9 := (by decide +kernel : Restrict 32351407200 600 560).sound hd hw8
  have hd : 6049713146400∣u := (by decide +kernel : Gain 32351407200 560 561 2399600).sound hd hw9
  have hc : Checks 6049713146400 856
      [784,748,714,680,660,630,595,560,525,476,450,440,392,385,374,340,308,280,264,240,210,196,165,140,136,126,107,96,80,77,63,56,51,40,35,28,21,18,16,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu


theorem descend_1087 (h : Aligned n p q 1086 V) (he : V=a 1086) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (1086+1)*(p-1)
  change a u+a 1086=a (u+1086) at hu
  have hd : 1298530200∣u := h.force_1087 he
  have hd : 118166248200∣u := (by decide +kernel : Gain 1298530200 1086 1092 1194600).sound hd hu
  have hd : 16070609755200∣u := (by decide +kernel : Gain 118166248200 1086 1088 2470650).sound hd hu
  have hc : Checks 16070609755200 1086
      [1020,952,880,816,770,728,700,660,650,616,595,560,520,476,442,408,385,374,340,308,280,264,240,210,192,165,140,136,130,120,105,91,78,75,64,56,51,39,34,26,20,16,14] := by decide +kernel
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hd hu

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.force_773
#print axioms A211384Reflect19.Aligned.force_857
#print axioms A211384Reflect19.Aligned.force_1087
#print axioms A211384Reflect19.Aligned.descend_773
#print axioms A211384Reflect19.Aligned.descend_857
#print axioms A211384Reflect19.Aligned.descend_1087
