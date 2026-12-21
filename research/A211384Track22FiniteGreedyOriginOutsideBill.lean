import A211384Track22FiniteGreedyOriginOutsideCharge

/-!
# Charging an intersection costs one allowance from each side and one product of retained common factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D : Nat→Nat}

theorem origin_outside_gcd (hx : x∣u*y) (hv : x∣v*z) : x∣Nat.gcd u v * (y*z) := by
  apply Nat.dvd_trans (Nat.dvd_gcd (Nat.dvd_mul_right_of_dvd hx z)
    (show x∣v*z*y from Nat.dvd_mul_right_of_dvd hv y))
  rw [Nat.mul_assoc,Nat.mul_assoc v,Nat.mul_comm z y,Nat.gcd_mul_right]

theorem OriginStrip.outside_cost_pos (h : OriginStrip D b)
    (hp : IsPrime p) (hz : 0<z) (hi : i∈originCaps p z) :
    0<originOutsideCost D p z i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  apply Finset.prod_pos
  intro u hu
  apply Finset.prod_pos
  intro v _
  exact Nat.gcd_pos_of_pos_left _ (h.pos ((corner_row_iff (Nat.mul_pos hp' hz)).mp
    (origin_outside_base hp' hz hi hu).1).1)

theorem OriginStrip.outside_meet (h : OriginStrip D b) (hp : 0<p) (hz : 0<z)
    (hi : i∈originCaps p z) :
    originOutsideMeet p z i∣originOutsideCost D p z i *
      (originBranchSpan b p z*originBranchSpan b (p*p) z) := by
  apply Nat.dvd_trans (origin_outside_gcd
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) (h.outside_base hp hz hi))
    (Nat.dvd_trans (Nat.gcd_dvd_right ..) (h.outside_top hp hz hi)))
  apply Nat.mul_dvd_mul_right
  rw [Nat.gcd_comm]
  apply Nat.dvd_trans (origin_gcd_prod _ _ _)
  apply Finset.prod_dvd_prod_of_dvd
  intro u _
  rw [Nat.gcd_comm]
  exact origin_gcd_prod _ _ _

def originOutsideTax (b p z : Nat) :=
  (originBranchSpan b p z*originBranchSpan b (p*p) z)^2

def originOutsideTrim (b p z i : Nat) := residual (originOutsideLoss p z i)
  (originOutsideTax b p z)

theorem origin_outside_trim_pos (hp : 0<p) (hz : 0<z) (b i : Nat) :
    0<originOutsideTrim b p z i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_outside_loss_pos hp hz i)

theorem OriginStrip.outside_bill (h : OriginStrip D b) (hp : 0<p) (hz : 0<z)
    (hi : i∈originCaps p z) :
    originOutsideTrim b p z i∣originOutsideEarlier p z i * originOutsideCost D p z i^2 := by
  rw [originOutsideTrim,residual_spec (origin_outside_loss_pos hp hz i),originOutsideTax,
    Nat.mul_assoc,←Nat.mul_pow]
  exact Nat.dvd_trans (origin_outside_route hp hz hi) (Nat.mul_dvd_mul_left _
    (pow_dvd_pow_of_dvd (h.outside_meet hp hz hi) _))

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.outside_bill
#print axioms A211384Rounding.OriginStrip.outside_meet
