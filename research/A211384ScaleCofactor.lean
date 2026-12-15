import A211384ScaleOrigin
import A211384BoxUpper

/-!
# Two proper divisor terms with a large reduced ratio at a doubling drop

For each fixed B, eventually every fall n requires a prime q greater
than the least prime factor h of n. The terms at n/q and n/h have
reduced ratio with both numerator and denominator greater than B.
Even when n has unboundedly many factors the reduced numerator
must contain a prime power greater than B.
-/

namespace A211384Scale
open Filter Finset OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem above_half (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 2*d ≤ n → C*a d < a (2*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (SuperGrowth.above_two C 4 1 (by decide) (by decide))
  filter_upwards [eventually_gt_atTop (C*a N)] with n hn d hd
  by_cases h : N≤d
  · exact hN d h (2*n) (by omega)
  exact (Nat.mul_le_mul_left C (increasing.monotone (by omega : d≤N))).trans_lt
    ((show C*a N<2*n by omega).trans_le (increasing.id_le _))

theorem modulus_excess (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, Fall n → ∀ d : ℕ, 0<d → 2*d≤n →
      ∃ q ∈ n.primeFactors, ¬missing (a (n/q)) (a d) ∣ B.factorial := by
  filter_upwards [above_half (4*B.factorial),eventually_ge_atTop 3] with n hg hn hf d hd₀ hd
  by_contra! h
  have h₀ : M n ∣ a d * B.factorial := by
    apply A211384BoxUpper.lcm_dvd_of_cofactors _ (by omega)
    intro p hp
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    have ht := Nat.div_pos (Nat.le_of_dvd (by omega : 0<n) hpn) hpr.pos
    exact (lift_iff (pos _ ht)).mpr (h p hp)
  have h₁ := Nat.le_of_dvd (Nat.mul_pos (pos d hd₀) (Nat.factorial_pos _)) h₀
  have h₂ := (low hn hf).trans (Nat.mul_le_mul_left _ h₁)
  rw [mul_comm (a d),←mul_assoc] at h₂
  exact (hg d hd).not_ge h₂

private theorem power_of_missing {X B : ℕ} (h : ¬ X ∣ B.factorial) :
    ∃ p k : ℕ, p.Prime ∧ B < p^k ∧ p^k ∣ X := by
  by_contra! hh
  apply h
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  apply Nat.dvd_factorial (pow_pos hp.pos _)
  exact le_of_not_gt fun h' => hh p k hp h' hk

theorem cofactor (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, Fall n →
      ∃ q ∈ n.primeFactors, n.minFac < q ∧
        B < missing (a (n/q)) (a (n/n.minFac)) ∧
        B < missing (a (n/n.minFac)) (a (n/q)) ∧
        ∃ p k : ℕ, p.Prime ∧ B < p^k ∧ p^k ∣ missing (a (n/q)) (a (n/n.minFac)) := by
  filter_upwards [modulus_excess B,eventually_ge_atTop 3] with n he hn hf
  have hh := Nat.minFac_prime (show n≠1 by omega)
  have hd : 0<n/n.minFac := Nat.div_pos (Nat.le_of_dvd (by omega : 0<n)
    (Nat.minFac_dvd n)) hh.pos
  have hb : 2*(n/n.minFac) ≤ n := by
    apply (Nat.mul_le_mul_right _ hh.two_le).trans
    exact Nat.mul_div_le ..
  obtain ⟨q,hq,h₀⟩ := he hf _ hd hb
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hq
  have h₁ := Nat.minFac_le_of_dvd hp.two_le hpn
  have h₂ : 0 < a (n/q) := pos _ (Nat.div_pos (Nat.le_of_dvd (by omega : 0<n) hpn) hp.pos)
  have h₃ : n.minFac < q := by
    by_contra! h
    apply h₀
    rw [missing,show q=n.minFac by omega,Nat.gcd_self,Nat.div_self (pos _ hd)]
    exact one_dvd _
  have h₄ : B < missing (a (n/q)) (a (n/n.minFac)) := by
    by_contra! h
    apply h₀
    exact Nat.dvd_factorial (Nat.div_pos
      (Nat.le_of_dvd h₂ (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ h₂)) h
  refine ⟨q,hq,h₃,h₄,?_,power_of_missing h₀⟩
  apply h₄.trans_le
  rw [missing,missing,Nat.gcd_comm]
  exact Nat.div_le_div_right (increasing.monotone (Nat.div_le_div_left h₁ hh.pos))

end A211384Scale
#print axioms A211384Scale.above_half
#print axioms A211384Scale.modulus_excess
#print axioms A211384Scale.cofactor
