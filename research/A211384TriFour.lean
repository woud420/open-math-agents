import A211384TriEight

/-!
# A fall cannot occur at four times a prime
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

variable {m q N n : ℕ}

theorem four_growth (hm : 200 ≤ m) (hn : 4*m ≤ N) (he : ¬Earlier N) :
    8*a m < a (4*m) := by
  by_cases h : m ≤ 2500000
  · exact (show 8*a m < a (2*m) by have := initial_forty (by omega) h; omega).trans
      (increasing (by omega))
  exact eight_interior (by omega) hn he

theorem half_floor (hm : 4 ≤ m) (hn : 4*m ≤ N) (he : ¬Earlier N)
    (hv : mult 2 (2*m)=2) :
    5 ≤ mult 2 m := by
  have hl := low_double (by omega) hv
  have h := four_growth (by omega : 200 ≤ m) hn he
  rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv,mult_eq 2 m] at h
  exact Nat.lt_of_mul_lt_mul_right (show 4*a m < mult 2 m*a m by omega)

theorem big_modulus (hm : 4 ≤ m) (hn : 4*m ≤ N) (he : ¬Earlier N)
    (hv : mult 2 (2*m)=2) (hw : 2 < mult 2 (2*m-1)) :
    2*a m < M (2*m) := by
  have h := Nat.mul_le_mul_right (a m) (half_floor hm hn he hv)
  rw [←mult_eq] at h
  have h₀ := pos m (by omega)
  rcases (drop_two (by omega) hv hw).2.1 with h₁|h₁ <;> omega

theorem four_descent (hp : q.Prime) (hn : 8*q ≤ N)
    (hv : mult 2 (4*q)=2) (hw : 2 < mult 2 (4*q-1)) : Earlier N := by
  by_contra he
  have h₀ := hp.two_le
  rw [show 4*q=2*(2*q) by omega] at hv hw
  have h₁ := big_modulus (by omega) (by omega) he hv hw
  have h₂ : M (2*(2*q))∣2*a (2*q) := by
    apply A211384Drop.from_cofactors (by omega)
    intro p hp'
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp'
    rcases hp'.dvd_mul.mp hd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h,
        Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact dvd_mul_left ..
    rcases hp'.dvd_mul.mp h with h'|h'
    · rw [(Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h',
        Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact dvd_mul_left ..
    rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp h',←mul_assoc,Nat.mul_div_cancel _ hp.pos]
    rw [show a (2*2)=2*a 2 by decide]
    exact Nat.mul_dvd_mul_left _ (term_dvd (dvd_mul_right ..))
  exact h₁.not_ge (Nat.le_of_dvd (Nat.mul_pos (by decide) (pos _ (by omega))) h₂)

end A211384Tri
#print axioms A211384Tri.four_growth
#print axioms A211384Tri.half_floor
#print axioms A211384Tri.big_modulus
#print axioms A211384Tri.four_descent
