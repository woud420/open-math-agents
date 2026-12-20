import A211384Track22FiniteJointLossSlopeRows

/-!
# An unconditional prime-power cover after charging the two earlier repeated-prime losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_push_pair (hp : 0<p) (hq : 0<q) (ht : IsPrime t)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (h₁ : r∣z/i) (h₂ : s∣z/j)
    (ha : (a (p*z)).factorization t≤(a (p*i)).factorization t)
    (hb : (a (q*z)).factorization t≤(a (q*j)).factorization t) :
    t^((requirement p q z).factorization t)∣
      jointPushLcm p z*jointPushLcm q z*jointBlockCell p q z r s := by
  have hz := Nat.zero_lt_of_lt hi.2.1
  have h₃ := joint_push_upper hp hr ht hi h₁ ha
  have h₄ := joint_push_upper hq hs ht hj h₂ hb
  have h₅ := joint_push_lcm_pos (z:=z) hp
  have h₆ := joint_push_lcm_pos (z:=z) hq
  have h₀ := Nat.pos_of_dvd_of_pos (joint_block_cell_need hp hq hr hs)
    (requirement_pos hp hq hz)
  have hu := positive (Nat.mul_pos hp hz)
  have hv := positive (Nat.mul_pos hq hz)
  have hw := positive (Nat.mul_pos hp (joint_block_corner hr).1)
  have hx := positive (Nat.mul_pos hq (joint_block_corner hs).1)
  have hy := Nat.mul_pos (positive hz) (modulus_pos (p*q*z))
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.mul_pos (Nat.mul_pos h₅ h₆) h₀).ne',joint_value_mul (Nat.mul_pos h₅ h₆) h₀,
    joint_value_mul h₅ h₆,requirement,jointBlockCell,jointCell,cornerRaw,
    joint_value_residual (Nat.mul_pos hu hv) hy,joint_value_residual (Nat.mul_pos hw hx) hy,
    joint_value_mul hu hv,joint_value_mul hw hx]
  omega

theorem joint_common_delete (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i)
    (hj : CornerIndex z j) (hr : r∈z.primeFactors) (h₁ : r∣z/i) (h₂ : r∣z/j) :
    cornerRaw p q z i j∣riseZ p q z := by
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hv := joint_index hr
  have h₀ := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1
  have hw := prime_cut_of_eq (prime_iff.mpr (Nat.mem_primeFactors.mp hr).1) h₀.symm hv
  refine Nat.dvd_trans (corner_earlier hp hq hi.1 hj.1 hv.1 hv.2.1 hv.2.2 ?_ ?_)
    (Finset.dvd_lcm ((prime_rows_iff hz).mpr hw))
  · exact (Nat.dvd_div_iff_mul_dvd (Nat.mem_primeFactors.mp hr).2.1).mpr
      (Nat.dvd_trans (Nat.mul_dvd_mul_right h₁ i) (by rw [hi.complement.2.2]))
  exact (Nat.dvd_div_iff_mul_dvd (Nat.mem_primeFactors.mp hr).2.1).mpr
    (Nat.dvd_trans (Nat.mul_dvd_mul_right h₂ j) (by rw [hj.complement.2.2]))

end A211384Rounding
#print axioms A211384Rounding.joint_push_pair
#print axioms A211384Rounding.joint_common_delete
