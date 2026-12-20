import A211384Track22FiniteGreedyOriginRestricted

/-!
# Assigning a single earlier multiplier to the repeated side without reducing the power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_raw_mono (hp : 0<p) (hq : 0<q) (hu : 0<u) (hv : 0<v)
    (hi : 0< i) (hj : 0<j) (hx : u∣i) (hy : v∣j) :
    cornerRaw p q z u v∣cornerRaw p q z i j :=
  corner_restrict (Nat.mul_pos (positive (Nat.mul_pos hp hu)) (positive (Nat.mul_pos hq hv)))
    (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj)))
    (Nat.mul_dvd_mul (divides (Nat.mul_dvd_mul_left _ hx)) (divides (Nat.mul_dvd_mul_left _ hy)))
    (Nat.dvd_refl _)

theorem origin_raw_foot (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : 0< i) (hu : CornerIndex z u) (hv : CornerIndex z v) (he : OriginInside p q i u v) :
    cornerRaw p q z u v∣originFoot p q z i := by
  rw [originFoot]
  split
  · exact origin_raw_mono hp hq hu.1 hv.1 hi hi he.1 (he.2 (by assumption))
  exact origin_raw_mono hp hq hu.1 hv.1 hi hz he.1 hv.2.2

theorem origin_product_lcm (hx : 0<x) (hy : 0<y) (d : Nat) :
    residual (x*y) d∣Nat.lcm (residual (x*x) d) (residual (y*y) d) := by
  apply (residual_spec (Nat.mul_pos hx hy)).mpr
  have h₁ := Nat.mul_dvd_mul (Nat.dvd_lcm_left x y) (Nat.dvd_lcm_right x y)
  rw [←Nat.pow_two,←Nat.pow_lcm_pow,Nat.pow_two,Nat.pow_two] at h₁
  exact Nat.dvd_trans h₁ (Nat.lcm_dvd
    ((residual_spec (Nat.mul_pos hx hx)).mp (Nat.dvd_lcm_left ..))
    ((residual_spec (Nat.mul_pos hy hy)).mp (Nat.dvd_lcm_right ..)))

theorem origin_diagonal (hp : 0<p) (hu : 0<u) (hv : 0<v)
    (ht : IsPrime t) (hd : t^w∣residual (cornerRaw p p z u v) d) :
    t^w∣residual (cornerRaw p p z u u) d ∨ t^w∣residual (cornerRaw p p z v v) d := by
  have hx := positive (Nat.mul_pos hp hu)
  have hy := positive (Nat.mul_pos hp hv)
  unfold cornerRaw at *
  rw [←residual_cancel (Nat.mul_pos hx hy)] at hd
  rw [←residual_cancel (Nat.mul_pos hx hx),←residual_cancel (Nat.mul_pos hy hy)]
  exact rise_two_powers
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos hx hx))
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos hy hy)) ht
    (Nat.dvd_trans hd (origin_product_lcm hx hy _))

end A211384Rounding
#print axioms A211384Rounding.origin_raw_mono
#print axioms A211384Rounding.origin_raw_foot
#print axioms A211384Rounding.origin_product_lcm
#print axioms A211384Rounding.origin_diagonal
