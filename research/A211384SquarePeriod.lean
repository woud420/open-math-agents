import A211384Rigidity

/-!
# The exceptional square case forces a multiple of nine

Write a(p) = 2^t and a(p²) = 2^s. The preceding term at p²−1
is 2^r (2^(s−r)−1) where r ≥ 3, 18 ∣ s−r, t ∣ s−r, and s−r ≥ 2t.
The small range a(3p²) ≤ 8a(p)^3 therefore forces s−r = 2t.
-/

namespace A211384SquarePeriod
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research A211384Multiples
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

/-- Below the cubic threshold both the exact multiple and the
divisibility of the prime exponent are forced. -/
theorem square_period {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : a p=2^t)
    (hv : IsPrimePow (a (3*p^2))) (hsmall : a (3*p^2)≤8*(a p)^3) :
    9 ∣ t ∧ ∃ r : ℕ, 3 ≤ r ∧ r ≤ t ∧
      a (p^2)-a (p^2-1)=2^r ∧ a (p^2)=2^r*(a p)^2 := by
  obtain ⟨v,hv'⟩ := prime_power_at_multiple_of_three (dvd_mul_right ..) hv
  have hA : a (p^2) ∣ 2^v := by rw [hv']; exact term_dvd (dvd_mul_left ..)
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hA
  have ht' : 1 < t := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have : p ≤ a p := A211384Prefix.increasing.id_le _
    omega
  obtain ⟨r,hr,hrt,hs',hdiv,he⟩ := square hp hp5 ht' ht hs
  have hlo : s < 3*t+3 := by
    have h₁ := A211384Prefix.increasing (show p^2 < 3*p^2 by nlinarith)
    have h₂ := h₁.trans_le hsmall
    rw [hs,ht,show (8:ℕ)=2^3 by decide,← pow_mul,← pow_add] at h₂
    have h₃ := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp h₂
    omega
  obtain ⟨k,hk⟩ := (Nat.dvd_lcm_left t 18).trans hdiv
  have hk' : k ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left t (show 3 ≤ k by omega)
    rw [mul_comm t 3] at this
    omega
  have hm : s-r=2*t := by
    have := Nat.mul_le_mul_left t hk'
    rw [mul_comm t 2] at this
    omega
  have h₉ := (Nat.dvd_lcm_right t 18).trans hdiv
  have hδ : a (p^2)-a (p^2-1)=2^r := by
    rw [hs,he,Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le (by omega)]
    exact Nat.sub_sub_self (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨by omega,r,hr,hrt,hδ,?_⟩
  rw [hs,ht,← pow_mul,← pow_add,show s=r+t*2 by omega]

/-- If nine does not divide the exponent of four, the lower bound is
automatic even if the intervening increment is large. -/
theorem cubic {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : a p = 4^j)
    (hv : IsPrimePow (a (3*p^2))) (h9 : ¬ 9 ∣ j) :
    8*(a p)^3 < a (3*p^2) := by
  have ht : a p=2^(2*j) := by rw [pow_mul,hj]; rfl
  by_contra! hh
  have := (square_period hp hp5 ht hv hh).1
  omega

end A211384SquarePeriod
