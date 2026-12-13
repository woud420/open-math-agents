import A211384BoxConstants

/-!
# Logarithmic weights on growing bands

Use the much smaller parameter k to absorb all fixed powers of
the logarithm of the right endpoint.
-/

noncomputable section
namespace A211384Vaughan
open Finset Filter Topology ArithmeticFunction A211384Box
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 1800000

theorem k_real : Tendsto (fun p => (k p:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp k_atTop

theorem budget_k (c : ℝ) (hc : 0 < c) :
    ∀ᶠ p : ℕ in atTop, budget (c*k p) p ≤ 403 * Real.log (k p) := by
  filter_upwards [scale_pos, k_pos, eventually_ge_atTop 1,
    k_real.eventually (eventually_ge_atTop ((c+1)*4^400)),
    (Real.tendsto_log_atTop.comp k_real).eventually (eventually_ge_atTop 1)]
    with p hK hk hp hc' hl
  change (c+1)*4^400 ≤ (k p:ℝ) at hc'
  change 1 ≤ Real.log (k p) at hl
  have hkp : (1:ℝ) ≤ k p*p :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (by exact_mod_cast hp)
  have h₁ : (⌊c*k p*p⌋₊:ℝ) + 1 ≤ (k p:ℝ)^402 := by
    calc
      _ ≤ (c+1)*k p*p := by
        linarith only [Nat.floor_le (by positivity : 0 ≤ c*k p*p),hkp]
      _ ≤ (c+1)*k p*(4*(k p:ℝ))^400 :=
        mul_le_mul_of_nonneg_left (k_upper hk hK) (by positivity)
      _ = (c+1)*4^400 * (k p:ℝ)^401 := by rw [mul_pow,pow_succ' _ 400, ← mul_assoc, mul_right_comm (c+1) (k p:ℝ), mul_assoc]
      _ ≤ (k p:ℝ)*(k p:ℝ)^401 := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := (pow_succ' _ 401).symm
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow] at h₂
  unfold budget
  push_cast at h₂
  linarith

theorem budget_k_limit (c : ℝ) (hc : 0 < c) (n : ℕ) :
    Tendsto (fun p : ℕ => budget (c*k p) p ^ n / (k p:ℝ)) atTop (𝓝 0) := by
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp
    k_real).const_mul ((403:ℝ)^n)
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards with p
    exact div_nonneg (pow_nonneg (budget_pos ..).le n) (by positivity)
  · filter_upwards [budget_k c hc] with p hp
    simp only [Function.comp_apply, one_mul, add_zero, ← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (budget_pos ..).le hp n) (by positivity)

theorem budget_k_small {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (B : ℝ) (n : ℕ) :
    ∀ᶠ p : ℕ in atTop, B*(budget (c*k p) p ^ n / (k p:ℝ)) ≤ ε := by
  have ht := (budget_k_limit c hc n).const_mul B
  rw [mul_zero] at ht
  exact ht.eventually (ge_mem_nhds hε)

end A211384Vaughan
