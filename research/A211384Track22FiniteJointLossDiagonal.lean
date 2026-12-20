import A211384Track22FiniteJointLossCutDescent

/-!
# The diagonal budget includes the normalized numerator at each prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_diagonal (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i)
    (hd : lossDiv p q i∣d) :
    a (p*i)*a (q*i)*riseNum p q i∣cornerBase p q z*d := by
  have hh := Nat.mul_pos hp hq
  have hv : a (p*q*i)∣modulus (p*q*z) :=
    (part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos hh hi.1)
      (Nat.mul_lt_mul_of_pos_left hi.2.1 hh) (Nat.mul_dvd_mul_left _ hi.2.2)
  have he : a i*a (p*q*i)∣cornerBase p q z := Nat.mul_dvd_mul (divides hi.2.2) hv
  rw [rise_num_terms hp hq hi.1]
  rw [loss_terms hp hq hi.1] at hd
  have hw (x y : Nat) : x*residual y x=y*residual x y := by
    calc
      _ = (residual x y*Nat.gcd x y)*residual y x := by rw [residual_mul]
      _ = (residual y x*Nat.gcd y x)*residual x y := by rw [Nat.gcd_comm y];ac_rfl
      _ = _ := by rw [residual_mul]
  rw [hw]
  exact Nat.mul_dvd_mul he hd

theorem joint_diagonal_deletion (hp : 0<p) (hq : 0<q) (hr : r∈z.primeFactors)
    (hd : riseZ p q z∣d) :
    a (p*(z/r))*a (q*(z/r))*riseNum p q (z/r)∣cornerBase p q z*d := by
  have hi := joint_index hr
  have hh := (Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1).symm
  have hw := prime_cut_of_eq (prime_iff.mpr (Nat.mem_primeFactors.mp hr).1) hh hi
  exact joint_diagonal hp hq hi (Nat.dvd_trans
    (Finset.dvd_lcm ((prime_rows_iff (Nat.zero_lt_of_lt hi.2.1)).mpr hw)) hd)

theorem joint_diagonal_square (hx : 0<x) (hy : 0<y) (hd : 0<d)
    (hh : x*y∣d^2) : residual x d^2∣residual x y := by
  apply (Nat.factorization_le_iff_dvd
    (Nat.pow_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..) hx)).ne'
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hx).ne').mp
  intro t
  have hv := joint_value_dvd (Nat.mul_pos hx hy) (Nat.pow_pos hd) hh t
  rw [joint_value_mul hx hy,joint_value_pow] at hv
  rw [joint_value_pow,joint_value_residual hx hd,joint_value_residual hx hy]
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_diagonal
#print axioms A211384Rounding.joint_diagonal_deletion
#print axioms A211384Rounding.joint_diagonal_square
