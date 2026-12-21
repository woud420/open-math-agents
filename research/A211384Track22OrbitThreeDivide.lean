import A211384Track22OrbitCenterBinary

/-!
# Charging three divisors while retaining their full common intersection
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_three_divide
    (ht : Nat.gcd (Nat.lcm x y) z ∣ Nat.lcm (Nat.gcd x z) (Nat.gcd y z))
    (hd : x∣n) (he : y∣n) (hf : z∣n) (ha : d∣x) (hb : d∣y) (hc : d∣z) :
    x*y*z*d∣n*(Nat.gcd x y*Nat.gcd x z*Nat.gcd y z) := by
  have h₂ : Nat.lcm x y*z ∣ n * Nat.gcd (Nat.lcm x y) z := by
    have ht := Nat.mul_dvd_mul_right (Nat.lcm_dvd (Nat.lcm_dvd hd he) hf)
      (Nat.gcd (Nat.lcm x y) z)
    rwa [Nat.mul_comm (Nat.lcm ..),Nat.gcd_mul_lcm] at ht
  have h₃ : Nat.gcd (Nat.lcm x y) z*d ∣ Nat.gcd x z*Nat.gcd y z := by
    have hu := Nat.mul_dvd_mul ht (Nat.dvd_gcd (Nat.dvd_gcd ha hc) (Nat.dvd_gcd hb hc))
    rwa [Nat.mul_comm (Nat.lcm ..),Nat.gcd_mul_lcm] at hu
  rw [←Nat.gcd_mul_lcm x y,Nat.mul_assoc (Nat.gcd x y),Nat.mul_assoc (Nat.gcd x y)]
  have ht := Nat.mul_dvd_mul_right h₂ d
  rw [Nat.mul_assoc n] at ht
  have hu := Nat.dvd_trans ht (Nat.mul_dvd_mul_left _ h₃)
  rw [Nat.mul_assoc (Nat.lcm ..)] at hu
  rw [Nat.mul_assoc (Nat.gcd ..),Nat.mul_left_comm n]
  rw [Nat.mul_assoc (Nat.lcm x y)]
  exact Nat.mul_dvd_mul_left _ hu

end A211384Rounding
#print axioms A211384Rounding.orbit_three_divide
