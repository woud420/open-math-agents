import A211384Track22FiniteOrbitThreeGcd

/-!
# The triple intersection survives the peak inequality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_three_peak (h : Peak p p z) (hi : i∣p*p*z) (hj : j∣p*p*z)
    (hl : p*z≤ i) (hm : p*z≤j) (hd : d∣p*z) (he : d∣i) (hf : d∣j) :
    a (p*z)*a z*a d<Nat.gcd (a (p*z)) (a i)*Nat.gcd (a (p*z)) (a j)*Nat.gcd (a i) (a j) := by
  have hp := h.pair.left.large
  have hz := h.base
  have ht := positive (by positivity : 0<p*z)
  have hx : 0<p*z := by positivity
  have h₁ := positive (by omega : 0< i)
  have h₂ := positive (by omega : 0<j)
  have h₃ := positive (by positivity : 0<p*p*z)
  have h₄ := orbit_three_divide (orbit_three_gcd ht h₁ h₂) (divides (show p*z∣p*p*z by
    rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..)) (divides hi) (divides hj)
    (divides hd) (divides he) (divides hf)
  have h₅ := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left (a i) ht)
    (Nat.gcd_pos_of_pos_left (a j) ht)) (Nat.gcd_pos_of_pos_left (a j) h₁)
  have h₆ := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (term_mono hl))
    (term_mono hm)))
    (Nat.le_of_dvd (Nat.mul_pos h₃ h₅) h₄)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (p*z)^2)
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left h.origin_short_loss h₅)
  rw [Nat.pow_two]
  exact le_trans (le_of_eq (by ac_rfl))
    (le_trans (Nat.mul_le_mul_right (a z) h₆) (le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_three_peak
