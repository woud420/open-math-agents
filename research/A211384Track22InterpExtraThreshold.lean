import A211384Track22InterpExtraQuadratic

/-!
# A cubic sufficient condition and a cubic consequence
-/
namespace A211384Rounding

variable {z q k m u r x y : Nat}

theorem interp_extra_threshold_aux (hy : 0<y)
    (hl : m*u^2*y<2*r^2*x)
    (hh : 2*k^2*x^3≤m*u^2*y^3) : k*x<r*y := by
  have ht := Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos hy (n:=2))
  rw [Nat.mul_assoc (m*u^2),←Nat.pow_succ'] at ht
  have hv := Nat.lt_of_le_of_lt hh ht
  have hs : (k*x)^2<(r*y)^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2*x)
    rw [Nat.mul_pow,Nat.mul_pow]
    rw [Nat.pow_succ x 2] at hv
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
      (Nat.lt_of_lt_of_le hv (Nat.le_of_eq (by ac_rfl)))
  exact Nat.lt_of_not_ge fun hl=>Nat.not_le_of_lt hs (Nat.pow_le_pow_left hl _)

theorem Peak.interp_extra_threshold (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hc : 2*G 2 q z≤a (z-1))
    (hh : 2*k^2*a z^3≤multiplier (2*q*z)*Q 2 z^2*a (z-1)^3) :
    k*a z<Q 2 (q*z)*a (z-1) :=
  interp_extra_threshold_aux (positive (by omega)) (h.interp_extra_quadratic hz hs hf hc) hh

theorem Peak.interp_extra_cubic (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hc : 2*G 2 q z≤a (z-1))
    (hk : 0<k) (hh : k*a z≤Q 2 (q*z)*a (z-1)) :
    k*multiplier (2*q*z)*Q 2 z^2<2*Q 2 (q*z)^3 := by
  have ht := Nat.mul_lt_mul_of_pos_left (h.interp_extra_quadratic hz hs hf hc) hk
  rw [Nat.mul_left_comm k (2*_)] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [Nat.pow_succ _ 2]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_trans (Nat.mul_le_mul_left _ hh) (Nat.le_of_eq (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.interp_extra_threshold_aux
#print axioms A211384Rounding.Peak.interp_extra_threshold
#print axioms A211384Rounding.Peak.interp_extra_cubic
