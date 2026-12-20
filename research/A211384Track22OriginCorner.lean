import A211384Track22OriginRungBase

/-!
# The contribution first visible at a pair of greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerRaw (p q z i j : Nat) :=
  residual (a (p*i)*a (q*j)) (a z*modulus (p*q*z))

def cornerOld (p q z i j : Nat) :=
  Nat.lcm (a z*modulus (p*q*z))
    (Nat.lcm (modulus (p*i)*a (q*j)) (a (p*i)*modulus (q*j)))

def cornerNew (p q z i j : Nat) :=
  residual (a (p*i)*a (q*j)) (cornerOld p q z i j)

theorem corner_restrict (hu : 0<u) (hx : 0<x) (hh : u∣x) (hd : y∣v) :
    residual u v∣residual x y :=
  (residual_spec hu).mpr (Nat.dvd_trans hh (Nat.dvd_trans
    ((residual_spec hx).mp (Nat.dvd_refl _)) (Nat.mul_dvd_mul_left _ hd)))

theorem corner_new_raw (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) :
    cornerNew p q z i j∣cornerRaw p q z i j := by
  have hh := Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj))
  exact corner_restrict hh hh (Nat.dvd_refl _) (Nat.dvd_lcm_left ..)

theorem corner_charge (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) :
    cornerNew p q z i j∣Nat.gcd (multiplier (p*i)) (multiplier (q*j)) := by
  have hh := Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj))
  apply Nat.dvd_gcd
  · apply (residual_spec hh).mpr
    have he : a (p*i)*a (q*j)=multiplier (p*i)*(modulus (p*i)*a (q*j)) := by
      rw [←Nat.mul_assoc,←multiplier_eq (Nat.mul_pos hp hi)]
    rw [he]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..))
  apply (residual_spec hh).mpr
  have he : a (p*i)*a (q*j)=multiplier (q*j)*(a (p*i)*modulus (q*j)) := by
    rw [Nat.mul_left_comm,←multiplier_eq (Nat.mul_pos hq hj)]
  rw [he]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (Nat.dvd_lcm_right ..) (Nat.dvd_lcm_right ..))

theorem corner_earlier (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j)
    (hu : 0<u) (hz : u<z) (hd : u∣z) (h₁ : i∣u) (h₂ : j∣u) :
    cornerRaw p q z i j∣lossDiv p q u := by
  have hh := Nat.mul_pos hp hq
  have he : a (p*q*u)∣modulus (p*q*z) :=
    (part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos hh hu)
      (Nat.mul_lt_mul_of_pos_left hz hh) (Nat.mul_dvd_mul_left _ hd)
  rw [loss_terms hp hq hu]
  exact corner_restrict (Nat.mul_pos (positive (Nat.mul_pos hp hi))
    (positive (Nat.mul_pos hq hj))) (Nat.mul_pos (positive (Nat.mul_pos hp hu))
    (positive (Nat.mul_pos hq hu))) (Nat.mul_dvd_mul (divides (Nat.mul_dvd_mul_left _ h₁))
    (divides (Nat.mul_dvd_mul_left _ h₂))) (Nat.mul_dvd_mul (divides hd) he)

end A211384Rounding
#print axioms A211384Rounding.corner_restrict
#print axioms A211384Rounding.corner_new_raw
#print axioms A211384Rounding.corner_charge
#print axioms A211384Rounding.corner_earlier
