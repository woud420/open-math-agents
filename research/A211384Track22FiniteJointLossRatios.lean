import A211384Track22FiniteJointLossRatio

/-!
# The square of every unaccounted denominator divides a single LCM over the earlier ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointRatioSet (p q z : Nat) :=
  ((z.primeFactors.erase p) ×ˢ (z.primeFactors.erase q)).filter fun v=>v.1≠v.2

def jointRatioFund (p q z : Nat) :=
  (jointRatioSet p q z).lcm (fun v=>jointRatio p q (z/v.1) (z/v.2))

theorem joint_ratio_mem (h : (r,s)∈jointRatioSet p q z) :
    r∈z.primeFactors ∧ s∈z.primeFactors ∧ r≠p ∧ s≠q ∧ r≠s := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp ha
  obtain ⟨he,hf⟩ := Finset.mem_erase.mp hc
  obtain ⟨hg,hh⟩ := Finset.mem_erase.mp hd
  exact ⟨hf,hh,he,hg,hb⟩

theorem joint_ratio_fund_pos (hp : 0<p) (hq : 0<q) :
    0<jointRatioFund p q z := by
  unfold jointRatioFund
  apply Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun _ h=>Finset.dvd_prod_of_mem _ h)
  apply Finset.prod_pos
  rintro ⟨r,s⟩ hv
  obtain ⟨hr,hs,_⟩ := joint_ratio_mem hv
  exact joint_ratio_pos hp hq (joint_index hr).1 (joint_index hs).1

theorem joint_ratio_use (v : Nat × Nat) (hv : v∈jointRatioSet p q z) :
    jointRatio p q (z/v.1) (z/v.2)∣jointRatioFund p q z :=
  Finset.dvd_lcm (f:=fun v : Nat × Nat=>jointRatio p q (z/v.1) (z/v.2)) hv

theorem Peak.joint_ratio_fund (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hv : riseZ p q z∣d) (hd : 0<d) :
    residual (requirement p q z) d^2∣jointRatioFund p q z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hh := requirement_pos hp hq (Nat.zero_lt_of_lt h.base)
  let y := residual (requirement p q z) d
  have hy : 0<y := Nat.pos_of_dvd_of_pos (residual_dvd ..) hh
  have hx : 0<jointRatioFund p q z := joint_ratio_fund_pos hp hq
  apply (Nat.factorization_le_iff_dvd (Nat.pow_pos hy).ne' hx.ne').mp
  intro t
  rw [joint_value_pow]
  by_cases hm : t∈y.primeFactors
  · obtain ⟨r,hr,s,ht,ha,hb,hc,he⟩ := h.joint_arrow_select hz hs hf hv hd hm
    have hj : (r,s)∈jointRatioSet p q z := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨ha,hr⟩,Finset.mem_erase.mpr ⟨hb,ht⟩⟩,hc⟩
    have hi : jointRatio p q (z/r) (z/s) ∣ jointRatioFund p q z :=
      joint_ratio_use (r,s) hj
    have hh' := Nat.dvd_trans (pow_dvd_pow_of_dvd he 2)
      (Nat.dvd_trans (joint_ratio_net hp hq hr ht hv hd) hi)
    rw [←Nat.pow_mul,Nat.mul_comm _ 2] at hh'
    exact ((Nat.mem_primeFactors.mp hm).1.pow_dvd_iff_le_factorization hx.ne').mp hh'
  have hi : y.factorization t=0 := by
    rw [←Nat.primeFactorsList_count_eq]
    exact List.count_eq_zero_of_not_mem (fun h=>hm (List.mem_toFinset.mpr h))
  rw [hi,Nat.mul_zero]
  exact Nat.zero_le _

end A211384Rounding
#print axioms A211384Rounding.joint_ratio_mem
#print axioms A211384Rounding.joint_ratio_use
#print axioms A211384Rounding.joint_ratio_fund_pos
#print axioms A211384Rounding.Peak.joint_ratio_fund
