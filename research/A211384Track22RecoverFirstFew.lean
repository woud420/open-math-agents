import A211384Track22RecoverFirstLeap

/-!
# Small moduli for a prime power or a product of two primes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.under_two (h : FirstTilt n z x y) (ht : 4419 ≤ t)
    (hn : t < n) (hp : 2 ≤ p) (hq : 2 ≤ q) (hu : p*q < 2*t) :
    a p * a q ≤ 56*a t := by
  wlog hh : p ≤ q generalizing p q
  · rw [Nat.mul_comm]
    exact this hq hp (by rwa [Nat.mul_comm]) (by omega)
  have hq' : q ≤ t := by have := Nat.mul_le_mul_right q hp; omega
  have hh' : a t ≤ 56*a t := by omega
  by_cases h₁ : 16 ≤ p
  · by_cases h₂ : 150 ≤ q
    · exact (h.inset h₁ h₂ (by omega) hn).le.trans hh'
    have hv : a 150*a 150 ≤ a 900 := by
      rw [←table_sound 150 (by decide) (by decide),←table_sound 900 (by decide) (by decide)]
      decide +kernel
    exact (Nat.mul_le_mul (term_mono (by omega : p ≤ 150)) (term_mono (by omega : q ≤ 150))).trans
      (hv.trans ((term_mono (by omega : 900 ≤ t)).trans hh'))
  have hv := term_mono (by omega : p ≤ 15)
  rw [show a 15 = 56 by decide] at hv
  exact Nat.mul_le_mul hv (term_mono hq')

theorem first_unit_power (hp : p.Prime) (he : p*p^k < 2*z) :
    modulus (p*p^k) ≤ a z := by
  have := Nat.mul_le_mul_right (p^k) hp.two_le
  rw [power_modulus (prime_iff.mpr hp)]
  exact term_mono (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.under_two
#print axioms A211384Rounding.LastFall.first_unit_power
