import A211384ExactPrevious

/-!
# When (a(q)+2)/3 is prime

Put F=a(q−1), E=a(q), r=(E+2)/3. In the first OrderPair case, no
proper divisor term of p−1 contains a factor r outside 3F. An odd
divisor divides q−1, while an even divisor with r dividing its term
would have a multiple of 3r larger than F at its index. In the
small-increase case this identifies the modulus exactly.
-/

namespace A211384ExactFactor
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
set_option maxHeartbeats 2000000

theorem modulus_bound {p q r : ℕ} (hq₀ : 32 ≤ q) (h : p+1=2*q)
    (hl : a (p-1)=(a q+2)*a (q-1)) (hr : r.Prime) (hr' : a q+2=3*r) :
    modulus (p-1) ∣ 3*a (q-1) := by
  apply Finset.lcm_dvd
  intro d hd
  have h₀ := Nat.pos_of_mem_properDivisors hd
  obtain ⟨hd',ht⟩ := Nat.mem_properDivisors.mp hd
  have hh : d ∣ 2*(q-1) := by rwa [show 2*(q-1) = p-1 by omega]
  by_cases htwo : 2 ∣ d
  · have h₁ : d < q := by
      obtain ⟨k,hk⟩ := hd'
      have h₂ : 2 ≤ k := Nat.lt_of_mul_lt_mul_left (show d*1 < d*k by omega)
      have h₃ := Nat.mul_le_mul_left d h₂
      rw [mul_comm d 2] at h₃
      omega
    have h₂ := increasing h₁
    have h₃ := (show 3 ∣ a 2 by decide).trans (term_dvd htwo)
    have h₄ := hq₀.trans (increasing.id_le q)
    have hc : ¬ r ∣ a d := by
      intro h₅
      have h₆ := (Nat.coprime_primes Nat.prime_three hr).mpr (by omega)
      have h₇ := Nat.le_of_dvd (positive _ h₀) (h₆.mul_dvd_of_dvd_of_dvd h₃ h₅)
      omega
    have h₅ := term_dvd hd'
    rw [hl,hr',mul_right_comm] at h₅
    exact (hr.coprime_iff_not_dvd.mpr hc).symm.dvd_of_dvd_mul_right h₅
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr htwo
  exact dvd_mul_of_dvd_right (term_dvd (hc.symm.dvd_of_dvd_mul_left hh)) _

theorem exact_modulus {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 32 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hplus : a (p+1)=(a q+2)*a q) (hpr : (a q).Prime)
    (hl : a (p-1)=(a q+2)*a (q-1))
    (hsmall : a (q*(p-1)) ≤ a ((q-1)*p)+a (q-1)*a p)
    (hr : r.Prime) (hr' : a q+2=3*r) :
    modulus (p-1) = 3*a (q-1) ∧ a (p-2)+3*a (q-1) ≥ a (p-1) := by
  have h₀ := A211384ExactPrevious.bound hp hq (by omega) h he hplus hpr hl hsmall
  have h₁ := OMA.A211384.prime_increment q (by omega) hq
  have h₂ : a (p-1)+2=(a q)^2+a q := by rw [hl,h₁]; ring
  have hn := step_bound (p-1) (by omega)
  rw [show p-1-1=p-2 by omega] at hn
  have h₃ := modulus_bound hq₀ h hl hr hr'
  have h₄ : a (q-1) ∣ modulus (p-1) := Finset.dvd_lcm (Nat.mem_properDivisors.mpr
    ⟨⟨2,by omega⟩,by omega⟩)
  obtain ⟨b,hb⟩ := h₄
  rw [hb,mul_comm 3] at h₃
  have h₅ := Nat.dvd_of_mul_dvd_mul_left (positive _ (by omega : 0 < q-1)) h₃
  have h₆ := (Nat.dvd_prime Nat.prime_three).mp h₅
  rcases h₆ with h₆|h₆
  · rw [h₆,mul_one] at hb; omega
  rw [h₆,mul_comm] at hb
  exact ⟨hb,by omega⟩

end A211384ExactFactor
