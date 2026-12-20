import A211384Track22FiniteJointLossPayment

/-!
# A single pair simultaneously breaks both row bounds and its cell bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointCharge (p q z k b : Nat) :=
  jointThreshold p q z k b*jointThreshold q p z k b*jointSmall p q z k b

theorem joint_charge_pos (hp : 0<p) (hq : 0<q) :
    0<jointCharge p q z k b :=
  Nat.mul_pos (Nat.mul_pos (joint_threshold_pos hp hq) (joint_threshold_pos hq hp))
    (joint_small_pos hp hq)

theorem joint_charge_bound (hz : 0<z) :
    jointCharge p q z k b^k≤(z^(2*z.primeFactors.card))^2 := by
  rw [jointCharge,Nat.mul_pow,Nat.mul_pow,Nat.mul_comm 2,Nat.pow_mul,
    Nat.pow_two,Nat.pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul (joint_threshold_bound hz) (joint_threshold_bound hz))
    (joint_small_bound hz)

def JointPair (p q z k b : Nat) :=
  ∃ r∈jointFront p z, ∃ s∈jointFront q z, z<jointRow p q z b r^k ∧
    z<jointRow q p z b s^k ∧ r*s<jointNet p q z b r s^k

theorem joint_no_pair (hp : 0<p) (hq : 0<q) (hn : ¬JointPair p q z k b) :
    jointCore p q z∣jointCharge p q z k b*b := by
  apply Finset.lcm_dvd
  rintro ⟨r,s⟩ hrs
  obtain ⟨hr,hs⟩ := Finset.mem_product.mp hrs
  change jointCell p q z r s∣_
  apply (residual_spec (joint_cell_pos hp hq (joint_front_mem hr).1 (joint_front_mem hs).1)).mp
  change jointNet p q z b r s∣_
  unfold jointCharge
  by_cases h₁ : jointRow p q z b r^k≤z
  · apply Nat.dvd_mul_right_of_dvd
    apply Nat.dvd_mul_right_of_dvd
    exact Nat.dvd_trans (joint_net_row hs) (Nat.dvd_trans
      (joint_low_dvd (g:=fun _=>z) h₁)
      (Finset.dvd_prod_of_mem (jointLow (jointRow p q z b) (fun _=>z) k) hr))
  by_cases h₂ : jointRow q p z b s^k≤z
  · rw [joint_net_swap]
    apply Nat.dvd_mul_right_of_dvd
    apply Nat.dvd_mul_left_of_dvd
    exact Nat.dvd_trans (joint_net_row hr) (Nat.dvd_trans
      (joint_low_dvd (g:=fun _=>z) h₂)
      (Finset.dvd_prod_of_mem (jointLow (jointRow q p z b) (fun _=>z) k) hs))
  have h₃ : jointNet p q z b r s^k≤r*s :=
    Nat.le_of_not_lt fun h=>hn ⟨r,hr,s,hs,by omega,by omega,h⟩
  apply Nat.dvd_mul_left_of_dvd
  let f := fun r=>jointLow (jointNet p q z b r) (r*·) k
  exact Nat.dvd_trans (joint_low_dvd (g:=(r*·)) h₃)
    (Nat.dvd_trans (Finset.dvd_prod_of_mem (f r) hs)
      (Finset.dvd_prod_of_mem (fun r=>∏ s∈jointFront q z,f r s) hr))

theorem Peak.joint_force (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hb : 0<b)
    (hk : 4*b^2*jointCharge p q z k b^2≤a (z-1)) :
    JointPair p q z k b := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  by_contra! he
  have ht := Nat.le_of_dvd (Nat.mul_pos (joint_charge_pos hp hq) hb)
    (joint_no_pair hp hq he)
  apply Nat.not_le_of_gt (h.joint_large hz hs hf hh)
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))
  rwa [Nat.mul_pow,Nat.mul_comm (_^2),←Nat.mul_assoc]

end A211384Rounding
#print axioms A211384Rounding.joint_charge_pos
#print axioms A211384Rounding.joint_charge_bound
#print axioms A211384Rounding.joint_no_pair
#print axioms A211384Rounding.Peak.joint_force
