import A211384SuperTripleBoundary

/-!
# Prime divisors of an interior reset
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Boundary
variable {i K : ℕ}

theorem not_power (hi : Reset C i) (hp : p.Prime) (k : ℕ) : i ≠ p^k := by
  rintro rfl
  obtain ⟨hi,he,_⟩ := hi
  cases k with
  | zero => simp at hi
  | succ k =>
    have h : M (p^(k+1)) ≤ a (p^k) := by
      apply Nat.le_of_dvd (apos (Nat.pow_pos hp.pos))
      apply Finset.lcm_dvd
      intro d hd
      obtain ⟨h₀,h₁⟩ := Nat.mem_properDivisors.mp hd
      obtain ⟨e,he',h⟩ := (Nat.dvd_prime_pow hp).mp h₀
      have h₂ : e≤k := by
        by_contra! hn
        rw [show e=k+1 by omega] at h
        omega
      exact term_dvd (by rw [h];exact pow_dvd_pow p h₂)
    exact (increasing (Nat.pow_lt_pow_right hp.one_lt (show k<k+1 by omega))).not_ge
      (he.trans_le h)

theorem two_primes (hi : Reset C i) (hk : a K≤C) (hp : p.Prime) (hd : p∣i) :
    ∃ q t, q.Prime ∧ p≠q ∧ i=p*q*t ∧ (K<p ∧ K<q ∨ 1<t) := by
  have h₁ := hi.1
  have h : ∃ q : ℕ, q.Prime ∧ q∣i ∧ p≠q := by
    by_contra! he
    exact not_power hi hp _ (Nat.eq_prime_pow_of_unique_prime_dvd
      (by omega) (fun hq hd => (he _ hq hd).symm))
  obtain ⟨q,hq,hdq,hne⟩ := h
  obtain ⟨t,ht⟩ := (hp.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).mul_dvd_of_dvd_of_dvd hd hdq
  refine ⟨q,t,hq,hne,ht,?_⟩
  have ht' := Nat.pos_of_mul_pos_left (show 0<p*q*t by omega)
  by_cases hh : 1<t
  · exact .inr hh
  rw [show t=1 by omega,mul_one] at ht
  subst i
  have h₂ := hi.2.2.trans_le (Nat.le_of_dvd (Nat.mul_pos (apos hp.pos) (apos hq.pos))
    (semi_bound hp hq))
  have h₃ := Nat.mul_le_mul_right q hp.two_le
  have h₄ := Nat.mul_le_mul_left p hq.two_le
  have h₅ := hp.pos
  have h₆ := hq.pos
  left
  constructor
  · by_contra! hu
    exact h₂.not_ge (Nat.mul_le_mul ((increasing.monotone hu).trans hk)
      (increasing.monotone (by omega)))
  by_contra! hu
  rw [mul_comm (a p)] at h₂
  exact h₂.not_ge (Nat.mul_le_mul ((increasing.monotone hu).trans hk)
    (increasing.monotone (by omega)))

end Boundary

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Boundary.not_power
#print axioms SuperGrowth.Triple.Boundary.two_primes
