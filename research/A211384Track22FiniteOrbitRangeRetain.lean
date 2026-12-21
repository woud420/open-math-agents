import A211384Track22FiniteOrbitThreeRangeHigh
import A211384Track22FiniteGreedyOriginWideBridgeDescent

/-!
# Using the exact slot bound before cancelling the middle exponents
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_range_retain (h : Peak p p z)
    (hh : a (z-1)<2*(slots p p z+1))
    (hi : i∣p*p*z) (hj : j∣p*p*z)
    (hl : i<p*p*z) (hm : j<p*p*z) (hi' : 0< i) (hj' : 0<j)
    (ha : d∣a (p*z)) (hb : d∣a i) (hc : d∣a j) :
    a (z-1)*a z*(a i*a j)*d<4*a (p*z)*
      (Nat.gcd (a (p*z)) (a i)*Nat.gcd (a (p*z)) (a j)*Nat.gcd (a i) (a j)) := by
  have hp := h.pair.left.large
  have hz := h.base
  have hx := Nat.mul_pos (by omega : 0<p) (by omega : 0<z)
  have hd := (part_spec (p*p*z) (p*p*z) (modulus (p*p*z))).mp (Nat.dvd_refl _)
  have he : p*z<p*p*z := by
    rw [Nat.mul_assoc]
    exact lt_mul_of_one_lt_left hx hp
  have hf : p*z∣p*p*z := by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..
  have ht := orbit_three_divide (orbit_three_gcd (positive hx) (positive hi') (positive hj'))
    (hd _ hx he hf) (hd _ hi' hl hi) (hd _ hj' hm hj) ha hb hc
  have h₁ := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left (a i) (positive hx))
    (Nat.gcd_pos_of_pos_left (a j) (positive hx))) (Nat.gcd_pos_of_pos_left (a j) (positive hi'))
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (modulus_pos _) h₁) ht
  have h₃ := Nat.mul_lt_mul_of_pos_right (h.origin_bridge_modulus hh) h₁
  apply Nat.lt_of_mul_lt_mul_left (a:=a (p*z))
  exact lt_of_eq_of_lt (by ac_rfl)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (a (z-1)*a z) h₂)
      (lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_eq h₃ (by ring))))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_range_retain
