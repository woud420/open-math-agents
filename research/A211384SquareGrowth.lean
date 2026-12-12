import A211384Multiples

/-!
# Higher growth for square indices with short prime exponent periods

The square Mersenne exponent is a multiple of lcm(2j,18). If 3 does
not divide j, then 9 periods of 2j are necessary. This raises the
cubic lower bound to a ninth power without assumptions on b or τ.
-/

namespace A211384SquareGrowth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research A211384Multiples
set_option maxHeartbeats 1000000

/-- If k full periods are necessary, a(3p²) is at least 16 a(p)^k. -/
theorem periods {p j k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : a p=4^j)
    (hv : IsPrimePow (a (3*p^2)))
    (hk : ∀ u : ℕ, 2 ≤ u → 9 ∣ j*u → k ≤ u) :
    16*(a p)^k ≤ a (3*p^2) := by
  have ht : a p=2^(2*j) := by rw [pow_mul,hj]; rfl
  have ht' : 1 < 2*j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at hj
    have : p ≤ a p := A211384Prefix.increasing.id_le _
    omega
  obtain ⟨v,hv'⟩ := prime_power_at_multiple_of_three (dvd_mul_right ..) hv
  have hA : a (p^2) ∣ 2^v := by rw [hv']; exact term_dvd (dvd_mul_left ..)
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hA
  obtain ⟨r,hr,_,hs',hdiv,_⟩ := square hp hp5 ht' ht hs
  obtain ⟨u,hu⟩ := (Nat.dvd_lcm_left (2*j) 18).trans hdiv
  have h₁ := (Nat.dvd_lcm_right (2*j) 18).trans hdiv
  have hu' : 2 ≤ u := by
    by_contra! hh
    have := Nat.mul_le_mul_left (2*j) (show u≤1 by omega)
    rw [mul_one] at this
    omega
  have h₉ : 9 ∣ j*u := by rw [mul_assoc] at hu; omega
  have h₂ := Nat.mul_le_mul_left (2*j) (hk u hu' h₉)
  have h₃ : s < v := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [← hs,hv']
    exact A211384Prefix.increasing (by nlinarith)
  rw [← hv',ht,show (16:ℕ)=2^4 by decide,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- If j is coprime to 3, there are at least nine full periods. -/
theorem ninth {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : a p=4^j)
    (hv : IsPrimePow (a (3*p^2))) (h : ¬ 3 ∣ j) :
    16*(a p)^9 ≤ a (3*p^2) := by
  apply periods hp hp5 hj hv
  intro u hu h₉
  have hc : Nat.Coprime 9 j := (Nat.prime_three.coprime_iff_not_dvd.mpr h).pow_left 2
  exact Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left h₉)

/-- When 9 does not divide j, three periods are still necessary. -/
theorem third {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : a p=4^j)
    (hv : IsPrimePow (a (3*p^2))) (h : ¬ 9 ∣ j) :
    16*(a p)^3 ≤ a (3*p^2) := by
  apply periods hp hp5 hj hv
  intro u hu h₉
  by_contra! hh
  rw [show u=2 by omega] at h₉
  omega

end A211384SquareGrowth
