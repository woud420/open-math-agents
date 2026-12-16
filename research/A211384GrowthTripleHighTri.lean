import A211384GrowthTripleHighDoubleCap
import A211384GrowthTripleHighRank

/-!
# Stronger floors by passing from tripling to doubling
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 600000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}
theorem high_triple (he : ¬Decrease N) (hn : 48000≤n) (hl : 3*n<N) :
    2^128 ≤ mult 3 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hu : n≤1664100
    · exact high_seed hn hu
    by_contra! h
    have h₀ := ih (n-1) (by omega) (by omega) (by omega)
    have h₁ := Nat.mul_le_mul_right (a (n-1)) h₀
    have h₂ := Nat.mul_le_mul_right (a n) (show mult 3 n ≤ 2^128-1 by omega)
    rw [←mult_eq] at h₁ h₂
    have h₃ := increasing (show 3*(n-1) < 3*n by omega)
    have ha : ∀ p ∈ n.primeFactors, n/p<48000 := by
      intro p hp
      obtain ⟨hpr,hd,hh⟩ := Nat.mem_primeFactors.mp hp
      by_contra! hy
      have h₄ := Nat.div_lt_self (show 0<n by omega) hpr.one_lt
      have h₅ := ih (n/p) h₄ hy (by omega)
      have h₆ := mono_prime he Nat.prime_three (show 1<n/p by omega) hpr.pos
        (.inl (by decide)) (by rwa [mul_assoc,Nat.mul_div_cancel' hd])
      rw [Nat.mul_div_cancel' hd] at h₆
      exact h.not_ge (h₅.trans h₆)
    have h₄ := greedy n (by omega)
    have h₅ := (Nat.mul_le_mul_left (2^128) (bound_modulus (by omega) ha)).trans high_ratio
    have h₆ := increasing (show 1664100<n by omega)
    omega


end A211384GrowthTriple
#print axioms A211384GrowthTriple.high_triple
