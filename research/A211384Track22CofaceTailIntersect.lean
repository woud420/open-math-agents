import A211384Track22OriginCornerFraction

/-!
# Intersecting two covers after removing their outer products
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tail_intersect (hs : 0<s) (hu : s∣u*x) (hv : s∣v*y) :
    s∣Nat.gcd u v*(x*y) := by
  apply (residual_spec hs).mp
  apply Nat.dvd_gcd
  · exact (residual_spec hs).mpr (by rw [←Nat.mul_assoc];exact Nat.dvd_mul_right_of_dvd hu _)
  exact (residual_spec hs).mpr (by
    rw [Nat.mul_comm x y,←Nat.mul_assoc]
    exact Nat.dvd_mul_right_of_dvd hv _)

theorem tail_intersect_bound (hs : 0<s)
    (hu : s∣u*i) (hv : s∣v*j) (hl : y<b*s)
    (hi : i^4≤y) (hj : j^4≤y) (hi' : 0< i) (hj' : 0<j) (hu' : 0<u) :
    y<(b*Nat.gcd u v)^2 := by
  have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hu') (Nat.mul_pos hi' hj'))
    (tail_intersect hs hu hv)
  have hw := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left _ hh)
  rw [←Nat.mul_assoc] at hw
  have ht : (i*j)^2≤y := by
    apply Nat.le_of_not_lt
    intro he
    have hh' := Nat.pow_lt_pow_left he (by decide : 2≠0)
    rw [←Nat.pow_mul,Nat.mul_pow] at hh'
    exact Nat.not_lt_of_ge (by rw [Nat.pow_two y];exact Nat.mul_le_mul hi hj) hh'
  apply Nat.lt_of_mul_lt_mul_right (a:=y)
  have hm := Nat.pow_lt_pow_left hw (by decide : 2≠0)
  rw [Nat.pow_two y,Nat.mul_pow] at hm
  exact Nat.lt_of_lt_of_le hm (Nat.mul_le_mul_left _ ht)

end A211384Rounding
#print axioms A211384Rounding.tail_intersect
#print axioms A211384Rounding.tail_intersect_bound
