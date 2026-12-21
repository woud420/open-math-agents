import A211384Track22FiniteGreedyOriginWideBridgeTop

/-!
# Combining the three upper cofactors before the final greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_bridge_modulus (h : Peak p p z)
    (hh : a (z-1)<2*(slots p p z+1)) :
    a (z-1)*modulus (p*p*z)*a z<4*a (p*z)^2 := by
  have hp := h.pair.left.large
  have hz := h.base
  have h₁ := Nat.mul_lt_mul_of_pos_right (h.origin_parallel_slots hh)
    (Nat.mul_pos (positive (by positivity : 0<p*z)) (positive (by omega : 0<z)))
  rw [Nat.pow_two,Nat.mul_assoc p p,←pitch hp (by positivity : 0<p*z)]
  apply lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_eq h₁ ?_)
  rw [Nat.mul_assoc 4,Nat.mul_left_comm (Q ..),quot]

theorem Peak.origin_bridge_gcd (h : Peak p p z)
    (hh : a (z-1)<2*(slots p p z+1))
    (hi : i∣p*p*z) (hj : j∣p*p*z)
    (hl : i<p*p*z) (hm : j<p*p*z) (hi' : 0< i) (hj' : 0<j) :
    a (z-1)*a z*(a i*a j)<4*a (p*z)*
      (Nat.gcd (a (p*z)) (a i)*Nat.gcd (a (p*z)) (a j)*Nat.gcd (a i) (a j)) := by
  have hp := h.pair.left.large
  have hz := h.base
  have hx := Nat.mul_pos (by omega : 0<p) (by omega : 0<z)
  have hd := (part_spec (p*p*z) (p*p*z) (modulus (p*p*z))).mp (Nat.dvd_refl _)
  have he : p*z<p*p*z := by
    rw [Nat.mul_assoc]
    exact lt_mul_of_one_lt_left hx hp
  have hf : p*z∣p*p*z := by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..
  have ht := A211384Rounding.origin_wide_gcd (positive hx) (positive hi') (positive hj') (modulus_pos _)
    (hd _ hx he hf) (hd _ hi' hl hi) (hd _ hj' hm hj)
  have h₁ := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left (a i) (positive hx))
    (Nat.gcd_pos_of_pos_left (a j) (positive hx))) (Nat.gcd_pos_of_pos_left (a j) (positive hi'))
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (modulus_pos _) h₁) ht
  have h₃ := Nat.mul_lt_mul_of_pos_right (h.origin_bridge_modulus hh) h₁
  apply Nat.lt_of_mul_lt_mul_left (a:=a (p*z))
  exact lt_of_eq_of_lt (by ac_rfl)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (a (z-1)*a z) h₂)
      (lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_eq h₃ (by ring))))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_bridge_modulus
#print axioms A211384Rounding.Peak.origin_bridge_gcd
