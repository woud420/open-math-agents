import A211384Track22FiniteGreedyOriginDebtRows

/-!
# The overlap in a prime direction grows by at least the entire inherited gcd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_debt_rises (hp : IsPrime p) (hz : 0<z) (hi : 0< i) (hd : i∣z)
    (he : ¬p∣z/i) :
    originDebtQ p i * Nat.gcd (Q p i) (Q (z/i) i) ∣ originDebtQ p z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hu := origin_debt_range hp hi hz (Nat.dvd_refl z)
    (by rw [Nat.div_self hz];exact fun h=>Nat.not_le_of_gt hp.large (Nat.le_of_dvd (by decide) h))
  let R := ∏ j∈originRows p z \ originRows p i,originRawLow 0 p j
  have hv : Nat.lcm (a z) (a (p*i)) = cofaceFree p z i * a z := by
    rw [cofaceFree,rise_residual_lcm (positive (Nat.mul_pos hp' hi)),Nat.lcm_comm]
  have h₁ : Q p z∣cofaceFree p z i * R := by
    rw [hv,←quot p z,Nat.mul_right_comm (cofaceFree ..)] at hu
    exact Nat.dvd_of_mul_dvd_mul_right (positive hz) hu
  have h₂ : originRawColumn 0 p z=R*originRawColumn 0 p i :=
    (Finset.prod_sdiff (f:=originRawLow 0 p)
      (show originRows p i⊆originRows p z from fun _ hj=>origin_rows_child hz hd he hp hj)).symm
  rw [origin_debt_column hp hz,origin_debt_column hp hi] at h₂
  have h₃ : cofaceFree p z i*Nat.gcd (Q p i) (Q (z/i) i)=Q p i := by
    conv => lhs;arg 1;arg 2;rw [←Nat.div_mul_cancel hd]
    rw [coface_free_eq hp' hi,residual_mul]
  apply Nat.dvd_of_mul_dvd_mul_right (q_pos hp' hz)
  rw [h₂]
  conv => rhs;rw [←h₃]
  convert Nat.mul_dvd_mul_left (originDebtQ p i * Nat.gcd (Q p i) (Q (z/i) i)) h₁ using 1;ac_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_debt_rises
