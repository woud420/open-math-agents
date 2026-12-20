import A211384Track22OriginPayment

/-!
# The multiplier pays for the entire cube of the preceding value
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slot_cube (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    a (z-1)^3<16*multiplier (p*q*z)*modulus z := by
  have hy := step_base_size hz
  have ht := Nat.mul_lt_mul_of_pos_left (h.slot_payment hz hs hf hh)
    (by decide : 0<4)
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc,(h.step_resets (by omega)
    (by omega) hs hf).1] at ht
  rw [Nat.pow_succ',show 16=4*4 by decide]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) ht

theorem Peak.slot_divisor (h : Peak p q z) (hz : 26≤z) :
    multiplier (p*q*z)∣Q p (q*z) := by
  rw [←delete_quot h.pair.left.large h.pair.right.large (by omega),←top_multiplier
    h.pair.left.large h.pair.right.large (by omega)]
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _

theorem Peak.slot_multiplier (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hu : 8*z*modulus z≤a (z-1)^3) :
    z<2*multiplier (p*q*z) ∧ z<2*Q p (q*z) := by
  have ht := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hu (h.slot_cube hz hs hf hh))
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hi := Nat.le_of_dvd (q_pos (by omega : 0<p)
    (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))) (h.slot_divisor hz)
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_cube
#print axioms A211384Rounding.Peak.slot_divisor
#print axioms A211384Rounding.Peak.slot_multiplier
