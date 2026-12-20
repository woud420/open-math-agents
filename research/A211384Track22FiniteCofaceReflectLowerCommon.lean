import A211384Track22FiniteCofaceReflectLower

/-!
# Removing the top multiplier before comparing the two earlier families
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_lower_common (h : Peak p q (r*x)) (hr : IsPrime r)
    (hn : r≠q) (hx : 1<x)
    (he : a (q*(r*x))=modulus (q*(r*x))) (ha : a (r*x)=modulus (r*x))
    (hb : 0<b) (hd : ReflectCost q r x b) (hn' : x≤2^n) :
    residual (G q r x) b∣(Nat.gcd (reflectLower q x) (reflectLower r x))^n := by
  have hq := h.pair.right
  have hq' := Nat.zero_lt_of_lt hq.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hx' := Nat.zero_lt_of_lt hx
  have hg := Nat.gcd_pos_of_pos_left (Q r x) (q_pos hq' hx')
  apply joint_gcd_power (reflect_lower_pos hq') (reflect_lower_pos hr')
  · apply Nat.dvd_trans _ (reflect_pitch hq hx' hn')
    have hv : Q q x=K q x*multiplier (q*x) := by
      apply Nat.eq_of_mul_eq_mul_right (positive hx')
      rw [quot,Nat.mul_right_comm,pitch hq.large hx',Nat.mul_comm (modulus _),←multiplier_eq
        (Nat.mul_pos hq' hx')]
    have hv' : residual (G q r x) (multiplier (q*x))∣K q x :=
      (residual_spec hg).mpr (by rw [←hv];exact Nat.gcd_dvd_left ..)
    have hw : Nat.gcd (G q r x) (multiplier (q*x))∣b := by
      rw [Nat.gcd_comm]
      apply Nat.dvd_trans _ (h.reflect_cost hr hn hx he hb hd)
      exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
        (Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))
    apply (residual_spec hg).mpr
    have := Nat.mul_dvd_mul hv' hw
    rwa [residual_mul] at this
  apply Nat.dvd_trans _ (reflect_pitch hr hx' hn')
  rw [←reset_quotient ha]
  exact Nat.dvd_trans (residual_dvd ..) (Nat.gcd_dvd_right ..)

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_lower_common
