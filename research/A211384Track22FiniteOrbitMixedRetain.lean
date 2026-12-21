import A211384Track22FiniteOrbitRangeDescent
import A211384Track22OrbitMixedPrice

/-!
# Three proper divisors and the mixed slot inequality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_mixed_retain (h : Peak p q z)
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : i∣p*q*z) (hj : j∣p*q*z)
    (hl : i<p*q*z) (hm : j<p*q*z) (hi' : 0< i) (hj' : 0<j)
    (ha : d∣a (p*z)) (hb : d∣a i) (hc : d∣a j) :
    a (z-1)*a z*(a i*a j)*d<3*a (q*z)*
      (Nat.gcd (a (p*z)) (a i)*Nat.gcd (a (p*z)) (a j)*Nat.gcd (a i) (a j)) := by
  have hq := h.pair.right.large
  have hp := h.pair.left.large
  have hz := h.base
  have hx := Nat.mul_pos (by omega : 0<p) (by omega : 0<z)
  have hd := (part_spec (p*q*z) (p*q*z) (modulus (p*q*z))).mp (Nat.dvd_refl _)
  have he : p*z<p*q*z := by
    rw [Nat.mul_comm p q,Nat.mul_assoc]
    exact lt_mul_of_one_lt_left hx hq
  have hf : p*z∣p*q*z := by rw [Nat.mul_comm p q,Nat.mul_assoc];exact Nat.dvd_mul_left ..
  have ht := orbit_three_divide (orbit_three_gcd (positive hx) (positive hi') (positive hj'))
    (hd _ hx he hf) (hd _ hi' hl hi) (hd _ hj' hm hj) ha hb hc
  have h₁ := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left (a i) (positive hx))
    (Nat.gcd_pos_of_pos_left (a j) (positive hx))) (Nat.gcd_pos_of_pos_left (a j) (positive hi'))
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (modulus_pos _) h₁) ht
  have h₃ := Nat.mul_lt_mul_of_pos_right ((h.orbit_mixed_price hh).2) h₁
  apply Nat.lt_of_mul_lt_mul_left (a:=a (p*z))
  exact lt_of_eq_of_lt (by ac_rfl)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (a (z-1)*a z) h₂)
      (lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_eq h₃ (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_mixed_retain
