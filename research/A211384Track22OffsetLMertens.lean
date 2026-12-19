import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

def cost (p : ℕ) : ℝ := Real.log p / (p - 1 : ℝ)
def mert (n : ℕ) : ℝ := ∑ p ∈ primesLE n, cost p

theorem cost_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ cost p := by
  have h : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  exact div_nonneg (Real.log_nonneg h) (sub_nonneg.mpr h)

theorem log_fact {n : ℕ} :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ primesLE n, n.factorial.factorization p * Real.log p := by
  have he : n.factorial.primeFactors = primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, hd, _⟩ => ⟨(hp.dvd_factorial.mp hd), hp⟩,
      fun ⟨hl,hp⟩ => ⟨hp,hp.dvd_factorial.mpr hl, factorial_ne_zero _⟩⟩
  have hh := Nat.prod_primeFactors_pow_factorization (factorial_ne_zero n)
  rw [he] at hh
  have hu : (n.factorial : ℝ) =
      ∏ p ∈ primesLE n, (p : ℝ) ^ n.factorial.factorization p := by exact_mod_cast hh
  rw [hu,Real.log_prod]
  · simp_rw [Real.log_pow]
  intro p hp
  exact pow_ne_zero _ (by exact_mod_cast (mem_primesLE.mp hp).2.ne_zero)

theorem lower_cost {n p : ℕ} (hp : p.Prime) :
    n.factorial.factorization p * Real.log p ≤ (n : ℝ)*cost p := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have he := Nat.sub_one_mul_factorization_factorial (n:=n) hp
  have h : (p-1 : ℝ) * (n.factorial.factorization p : ℝ) ≤ (n : ℝ) := by
    rw [show (p:ℝ)-1=↑(p-1) by rw [Nat.cast_sub hp.one_le,Nat.cast_one]]
    exact_mod_cast (he.le.trans (Nat.sub_le _ _))
  unfold cost
  rw [←mul_div_assoc, le_div_iff₀ (by linarith)]
  convert mul_le_mul_of_nonneg_right h (Real.log_nonneg hp'.le) using 1
  ring

theorem upper_cost {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (n : ℝ)*cost p ≤ n.factorial.factorization p * Real.log p +
      (Nat.log p n : ℝ) * Real.log p + Real.log p := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have he := Nat.sub_one_mul_factorization_factorial (n:=n) hp
  have hb := List.sum_le_card_nsmul (p.digits n) (p-1)
    (fun _ hi => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hi))
  rw [Nat.length_digits _ _ hp.one_lt hn, smul_eq_mul, Nat.mul_comm] at hb
  have h : (n : ℝ) ≤ (p-1 : ℝ) * ((n.factorial.factorization p : ℝ) +
      Nat.log p n + 1) := by
    rw [show (p:ℝ)-1=↑(p-1) by rw [Nat.cast_sub hp.one_le,Nat.cast_one]]
    have h' : n ≤ (p-1) * (n.factorial.factorization p + Nat.log p n + 1) := by
      rw [Nat.add_assoc,Nat.mul_add,he]
      omega
    exact_mod_cast h'
  unfold cost
  rw [←mul_div_assoc, div_le_iff₀ (by linarith)]
  convert mul_le_mul_of_nonneg_right h (Real.log_nonneg hp'.le) using 1
  ring

theorem mert_bounds {n : ℕ} (hn : 0<n) :
    Real.log n - 1 ≤ mert n ∧ mert n ≤ Real.log n + 10 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ := Finset.sum_le_sum (s:=primesLE n)
    (fun p hp => lower_cost (n:=n) (mem_primesLE.mp hp).2)
  have h₂ := Finset.sum_le_sum (s:=primesLE n)
    (fun p hp => upper_cost (n:=n) hn.ne' (mem_primesLE.mp hp).2)
  rw [←log_fact, ←Finset.mul_sum] at h₁
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,←log_fact,
    ←Chebyshev.psi_eq_sum_mul_log_prime, ←Chebyshev.theta_eq_sum_primesLE_log] at h₂
  constructor
  · apply le_of_mul_le_mul_left _ hn'
    have hc := Stirling.le_log_factorial_stirling hn.ne'
    have hx := Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n : ℝ))
    have hy := Real.log_nonneg (by linarith [Real.two_le_pi] : 1 ≤ 2 * Real.pi)
    unfold mert
    linarith
  · apply le_of_mul_le_mul_left _ hn'
    have hc := Real.log_le_log (by exact_mod_cast n.factorial_pos : 0 < (n.factorial : ℝ))
      (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ)^n)
    rw [Real.log_pow] at hc
    have hx := Chebyshev.psi_le_const_mul_self hn'.le
    have hy := Chebyshev.theta_le_log4_mul_x hn'.le
    have ht := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
      (by norm_num : 0 < (4:ℝ))) hn'.le
    unfold mert
    linarith


end
end OffsetSieve
