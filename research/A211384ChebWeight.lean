import A211384ChebFloor

/-!
# Explicit bounds on the factorial quotient

The error term in Stirling's formula only needs a constant
bound after subtracting the half-logarithm.
-/

noncomputable section
namespace A211384Cheb
open Real Stirling
set_option maxHeartbeats 2400000

def main (y : ℝ) := y * log y - y

theorem fac_error {n : ℕ} (hn : 0 < n) :
    main n ≤ fac n ∧ fac n ≤ main n + log n + 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hl := log_stirlingSeq_bounded_by_constant n
  have hu : log (stirlingSeq (n+1)) ≤ log (stirlingSeq 1) :=
    log_stirlingSeq'_antitone (Nat.zero_le n)
  rw [stirlingSeq_one,log_div (by positivity) (by positivity),log_exp,log_sqrt (by norm_num)] at hu
  rw [log_stirlingSeq_formula,log_div (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity)] at hl hu
  unfold fac main
  constructor <;> linarith [log_natCast_nonneg (n+1),log_two_gt_d9,log_two_lt_d9]

def rate := 15*log 2 + 10*log 3 + 6*log 5 - log 30

theorem rate_lower : 24 ≤ rate := by
  have h₃ : log ((2:ℝ)^3) ≤ log ((3:ℝ)^2) := log_le_log (by norm_num) (by norm_num)
  have h₅ : log ((2:ℝ)^2) ≤ log 5 := log_le_log (by norm_num) (by norm_num)
  have h₃₀ : log 30 ≤ log ((2:ℝ)^5) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow,log_pow] at h₃
  rw [log_pow] at h₅ h₃₀
  unfold rate
  norm_num at h₃ h₅ h₃₀
  linarith [log_two_gt_d9]

private theorem scales {x : ℝ} (hx : 0 < x) :
    main (30*x) - main (15*x) - main (10*x) - main (6*x) + main x = rate * x := by
  unfold main rate
  have h₁ : log 30 = log 2 + log 15 := by
    rw [←log_mul (by norm_num) (by norm_num)]
    norm_num
  have h₂ : log 30 = log 3 + log 10 := by
    rw [←log_mul (by norm_num) (by norm_num)]
    norm_num
  have h₃ : log 30 = log 5 + log 6 := by
    rw [←log_mul (by norm_num) (by norm_num)]
    norm_num
  simp only [log_mul (by norm_num : (30:ℝ) ≠ 0) hx.ne',
    log_mul (by norm_num : (15:ℝ) ≠ 0) hx.ne',log_mul (by norm_num : (10:ℝ) ≠ 0) hx.ne',
    log_mul (by norm_num : (6:ℝ) ≠ 0) hx.ne']
  linear_combination 15*x*h₁ + 10*x*h₂ + 6*x*h₃

theorem weight_error {m : ℕ} (hm : 0 < m) :
    rate*m - 3*(log (30*m)+1) ≤ weight m ∧
      weight m ≤ rate*m + 2*(log (30*m)+1) := by
  have hu (k : ℕ) (hk : 0 < k) (hk' : k ≤ 30) :
      main (k*m:ℕ) ≤ fac (k*m) ∧ fac (k*m) ≤ main (k*m:ℕ) + log (30*m) + 1 := by
    obtain ⟨h₀,h₁⟩ := fac_error (Nat.mul_pos hk hm)
    refine ⟨h₀,h₁.trans ?_⟩
    gcongr
    exact_mod_cast Nat.mul_le_mul_right m hk'
  have h₁ := hu 30 (by decide) (by decide)
  have h₂ := hu 15 (by decide) (by decide)
  have h₃ := hu 10 (by decide) (by decide)
  have h₄ := hu 6 (by decide) (by decide)
  have h₅ := hu 1 (by decide) (by decide)
  rw [one_mul] at h₅
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at h₁ h₂ h₃ h₄
  unfold weight
  constructor <;> linarith [scales (show 0 < (m:ℝ) by positivity)]
end A211384Cheb
