import A211384Track22FiniteOrbitRangeStrong

/-!
# A power of the predecessor below the square of the combined gcd bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_range_pay {X Y B D : Nat}
    (hy : 1296≤Y) (hd : 28≤D) (he : Y^3<36*X)
    (hh : X^(2*i+1)*D<28*B^2*Y^(2*i)) :
    Y^(3*i+2)<B^2 := by
  have hv : Y^5≤X^2 := by
    have ht := Nat.pow_le_pow_left he.le 2
    rw [←Nat.pow_mul,Nat.mul_pow] at ht
    apply Nat.le_of_mul_le_mul_left _ (show 0<1296 by decide)
    exact le_trans (Nat.mul_le_mul_right _ hy) (by rw [←Nat.pow_succ'];exact ht)
  have hu : Y^2≤X := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<36 by decide)
    exact le_trans (Nat.mul_le_mul_right _ (show 36≤Y by omega)) (by
      rw [←Nat.pow_succ'];exact he.le)
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_left hv i) hu
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_succ] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=28*Y^(2*i))
  have hl := lt_of_le_of_lt (Nat.mul_le_mul ht hd) hh
  rw [show 5*i+2=3*i+2+2*i by omega,Nat.pow_add _ (3*i+2)] at hl
  exact lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_eq hl (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.orbit_range_pay
