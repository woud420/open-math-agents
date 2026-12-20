import A211384Track22OriginCount

/-!
# A quadratic bound for every pair when the slot count is small
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_quadratic (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hc : 2*(slots p q z+1)≤a (z-1)) :
    multiplier (p*q*z)*Q p z^2*a (z-1)<2*Q p (q*z)^2*a z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hh := h.crossing (by omega)
  exact interp_extra_quadratic_aux (mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))) hh.slots_ge
    (q_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
    (h.step_strict (by omega) (by omega) hs hf) hh.loss_slots
    (h.origin_count hz hs hf (by omega) hc)

theorem Peak.origin_cubic (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hc : 2*(slots p q z+1)≤a (z-1))
    (hk : 0<k) (hh : k*a z≤Q p (q*z)*a (z-1)) :
    k*multiplier (p*q*z)*Q p z^2<2*Q p (q*z)^3 := by
  have ht := Nat.mul_lt_mul_of_pos_left (h.origin_quadratic hz hs hf hc) hk
  rw [Nat.mul_left_comm k (2*_)] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [Nat.pow_succ _ 2]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_trans (Nat.mul_le_mul_left _ hh) (Nat.le_of_eq (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_quadratic
#print axioms A211384Rounding.Peak.origin_cubic
