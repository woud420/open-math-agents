import A211384Track22FiniteJointLossDiagonal

/-!
# Residual loss squares divide the normalized cross ratios of two earlier quotient pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointRatio (p q i j : Nat) :=
  residual (Q p i*Q q j) (Q q i*Q p j*(riseNum p q i*riseNum p q j))

theorem joint_ratio_pos (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) :
    0<jointRatio p q i j :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos (q_pos hp hi) (q_pos hq hj))

theorem joint_ratio_terms (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) :
    jointRatio p q i j=residual (a (p*i)*a (q*j))
      (a (q*i)*a (p*j)*(riseNum p q i*riseNum p q j)) := by
  rw [jointRatio,←residual_scale (Nat.mul_pos (q_pos hp hi) (q_pos hq hj))
    (Nat.mul_pos (positive hi) (positive hj)), Nat.mul_mul_mul_comm (Q p i),
    Nat.mul_right_comm (Q q i*_),
    Nat.mul_mul_mul_comm (Q q i),quot,quot,quot,quot]

theorem joint_ratio_square (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i)
    (hj : CornerIndex z j) (hx : lossDiv p q i∣d) (hy : lossDiv p q j∣d) (hd : 0<d) :
    jointArrow p q z d i j^2 ∣ jointRatio p q i j := by
  have h₀ := Nat.mul_pos (positive (Nat.mul_pos hp hi.1)) (positive (Nat.mul_pos hq hj.1))
  have h₁ := Nat.mul_pos (positive (Nat.mul_pos hq hi.1)) (positive (Nat.mul_pos hp hj.1))
  have h₂ : 0<cornerBase p q z := Nat.mul_pos (positive (Nat.zero_lt_of_lt hi.2.1))
    (modulus_pos _)
  have h₃ := Nat.mul_pos (rise_num_pos hp hq hi.1) (rise_num_pos hp hq hj.1)
  rw [joint_ratio_terms hp hq hi.1 hj.1,jointArrow,cornerRaw,←residual_cancel h₀]
  apply joint_diagonal_square h₀ (Nat.mul_pos h₁ h₃) (Nat.mul_pos h₂ hd)
  rw [Nat.pow_two]
  exact Nat.dvd_trans (dvd_of_eq (by ac_rfl))
    (Nat.mul_dvd_mul (joint_diagonal hp hq hi hx) (joint_diagonal hp hq hj hy))

theorem joint_ratio_net (hp : 0<p) (hq : 0<q) (hr : r∈z.primeFactors)
    (hs : s∈z.primeFactors) (hv : riseZ p q z∣d) (hd : 0<d) :
    jointNet p q z d r s^2 ∣ jointRatio p q (z/r) (z/s) := by
  have hh (u : Nat) (hu : u∈z.primeFactors) : lossDiv p q (z/u)∣d := by
    have hi := joint_index hu
    have hh := (Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hu).2.1).symm
    have hw := prime_cut_of_eq (prime_iff.mpr (Nat.mem_primeFactors.mp hu).1) hh hi
    exact Nat.dvd_trans (Finset.dvd_lcm ((prime_rows_iff (Nat.zero_lt_of_lt hi.2.1)).mpr hw)) hv
  exact joint_ratio_square hp hq (joint_index hr) (joint_index hs) (hh r hr) (hh s hs) hd

end A211384Rounding
#print axioms A211384Rounding.joint_ratio_pos
#print axioms A211384Rounding.joint_ratio_terms
#print axioms A211384Rounding.joint_ratio_square
#print axioms A211384Rounding.joint_ratio_net
