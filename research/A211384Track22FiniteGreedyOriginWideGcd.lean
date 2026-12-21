import A211384Track22FiniteGreedyOriginWideLimit

/-!
# The overlap of three divisors accounting for a repeated peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_wide_gcd (hx : 0<x) (hy : 0<y) (hz : 0<z) (hn : 0<n)
    (hd : x∣n) (he : y∣n) (hf : z∣n) :
    x*y*z∣n*(Nat.gcd x y*Nat.gcd x z*Nat.gcd y z) := by
  have hx' := Nat.gcd_pos_of_pos_left y hx
  have hy' := Nat.gcd_pos_of_pos_left z hx
  have hz' := Nat.gcd_pos_of_pos_left z hy
  apply (Nat.factorization_le_iff_dvd (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne'
    (Nat.mul_pos hn (Nat.mul_pos (Nat.mul_pos hx' hy') hz')).ne').mp
  intro t
  have h₁ := joint_value_dvd hx hn hd t
  have h₂ := joint_value_dvd hy hn he t
  have h₃ := joint_value_dvd hz hn hf t
  rw [origin_value_mul (Nat.mul_pos hx hy) hz,origin_value_mul hx hy,
    origin_value_mul hn (Nat.mul_pos (Nat.mul_pos hx' hy') hz'),
    origin_value_mul (Nat.mul_pos hx' hy') hz',origin_value_mul hx' hy',
    Nat.factorization_gcd hx.ne' hy.ne',Nat.factorization_gcd hx.ne' hz.ne',
    Nat.factorization_gcd hy.ne' hz.ne',Finsupp.inf_apply,Finsupp.inf_apply,Finsupp.inf_apply]
  omega

theorem Peak.origin_wide_gcd (h : Peak p p z) (hi : i∣p*p*z) (hj : j∣p*p*z)
    (hl : p*z≤ i) (hm : p*z≤j) :
    a (p*z)*a z<Nat.gcd (a (p*z)) (a i)*Nat.gcd (a (p*z)) (a j)*Nat.gcd (a i) (a j) := by
  have hp := h.pair.left.large
  have hz := h.base
  have ht := positive (by positivity : 0<p*z)
  have hx : 0<p*z := by positivity
  have h₁ := positive (by omega : 0< i)
  have h₂ := positive (by omega : 0<j)
  have h₃ := positive (by positivity : 0<p*p*z)
  have h₄ := A211384Rounding.origin_wide_gcd ht h₁ h₂ h₃ (divides (show p*z∣p*p*z by
    rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..)) (divides hi) (divides hj)
  have h₅ := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left (a i) ht)
    (Nat.gcd_pos_of_pos_left (a j) ht)) (Nat.gcd_pos_of_pos_left (a j) h₁)
  have h₆ := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (term_mono hl)) (term_mono hm))
    (Nat.le_of_dvd (Nat.mul_pos h₃ h₅) h₄)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (p*z)^2)
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left h.origin_short_loss h₅)
  rw [Nat.pow_two]
  exact le_trans (le_of_eq (by ac_rfl))
    (le_trans (Nat.mul_le_mul_right (a z) h₆) (le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.origin_wide_gcd
#print axioms A211384Rounding.Peak.origin_wide_gcd
