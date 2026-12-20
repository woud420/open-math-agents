import A211384Track22FiniteTieSupplyUniform

/-!
# Charging just the increment after taking the least common multiple with all earlier rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieIncrement (p d i : Nat) :=
  residual (a (p*i)) (Nat.lcm (modulus (p*i)) d)

theorem tie_increment_pos (hp : 0<p) (hi : 0< i) : 0<tieIncrement p d i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos hp hi))

theorem tie_increment_charge (hp : 0<p) (hi : 0< i) :
    tieIncrement p d i∣multiplier (p*i) := by
  apply (residual_spec (positive (Nat.mul_pos hp hi))).mpr
  exact Nat.dvd_trans (by rw [multiplier_eq (Nat.mul_pos hp hi)] :
    a (p*i)∣multiplier (p*i)*modulus (p*i)) (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left ..))

theorem tie_increment_factor (hp : 0<p) (hi : 0< i) (hh : b∣d) :
    tieIncrement p d i∣residual (a (p*i)) b := by
  have hh' := positive (Nat.mul_pos hp hi)
  apply (residual_spec hh').mpr
  exact Nat.dvd_trans ((residual_spec hh').mp (Nat.dvd_refl _))
    (Nat.mul_dvd_mul_left _ (Nat.dvd_trans hh (Nat.dvd_lcm_right ..)))

theorem tie_increment_paid (hp : IsPrime p) (hi : 0< i) (hh : d∣c)
    (ha : a i∣c) (he : ∀ j, 0<j → j< i → j∣i → a (p*j)∣c) :
    a (p*i)∣tieIncrement p d i*c := by
  have hp' := hp.large
  have hv := positive (Nat.mul_pos (by omega : 0<p) hi)
  exact Nat.dvd_trans ((residual_spec hv).mp (Nat.dvd_refl _))
    (Nat.mul_dvd_mul_left _ (Nat.lcm_dvd (tie_fund_mod hp hi ha he) hh))

theorem tie_increment_joint (hp : 0<p) (hi : 0< i) (hj : 0<j)
    (hh : a (p*i)∣b) (ht : a (p*j)∣d) :
    Nat.Coprime (tieIncrement p d i) (tieIncrement p b j) := by
  have hc : Nat.Coprime (residual (a (p*i)) (a (p*j))) (residual (a (p*j)) (a (p*i))) := by
    unfold residual
    rw [Nat.gcd_comm (a (p*j))]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (positive (Nat.mul_pos hp hi)))
  exact coprime_sub (tie_increment_factor hp hi ht)
    (coprime_sub (tie_increment_factor hp hj hh) hc.symm).symm

end A211384Rounding
#print axioms A211384Rounding.tie_increment_pos
#print axioms A211384Rounding.tie_increment_charge
#print axioms A211384Rounding.tie_increment_factor
#print axioms A211384Rounding.tie_increment_paid
#print axioms A211384Rounding.tie_increment_joint
