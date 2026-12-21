import A211384Track22CofaceWalkPower

/-!
# Accumulating small losses along equal blocks of a walk
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_gain (he : b≤c)
    (hg : y*(b*m)^t≤(c*j)^t)
    (hr : c^(t*i+1)*j^(t*i)*y<b^(t*i+1)*m^(t*i)*x) : y^(i+1)<x := by
  have ht := Nat.pow_le_pow_left hg i
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_pow,Nat.mul_pow] at ht
  rw [Nat.pow_succ,Nat.pow_succ b,Nat.mul_right_comm (c^_) c,
    Nat.mul_right_comm (b^_) b] at hr
  have hu := Nat.mul_le_mul_right y (Nat.mul_le_mul ht he)
  have hw := Nat.lt_of_le_of_lt hu hr
  apply Nat.lt_of_mul_lt_mul_left (a:=b^(t*i)*m^(t*i)*b)
  rw [Nat.pow_succ]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl :
    b^(t*i)*m^(t*i)*b*(y^i*y)=y^i*(b^(t*i)*m^(t*i))*b*y)) hw

theorem orbit_gain_rate (hy : 7≤y) (hk : 2≤k) : y+1+3*k≤k*y := by
  have ht := Nat.mul_le_mul_right (y-7) hk
  rw [Nat.mul_sub k] at ht
  have := Nat.mul_le_mul_left k hy
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_gain
#print axioms A211384Rounding.orbit_gain_rate
