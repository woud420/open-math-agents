import A211384BoxCauchy
import A211384BoxMoments

/-!
# From the harmonic moments to a vanishing normalized sum

The square of each normalized triangle sum is bounded by a fixed
constant times the eighth power of the logarithmic budget divided by K.
-/

noncomputable section
namespace A211384Vaughan
open Filter Topology Finset ArithmeticFunction

def moment (N : ℕ) (f : ℕ → ℝ) := ∑ n ∈ Ioc 0 N, |f n|^2 / n

theorem moment_nonneg (N : ℕ) (f : ℕ → ℝ) : 0 ≤ moment N f := by
  unfold moment
  positivity

theorem longMu_budget (U : ℕ) {c : ℝ} {p : ℕ} (hN : 1 ≤ ⌊c*p⌋₊) :
    moment ⌊c*p⌋₊ (longMu U) ≤ budget c p ^ 4 := by
  apply (longMu_moment U hN).trans
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hN)))
  exact add_le_add_right (Real.log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)) _

theorem high_budget (U : ℕ) {c : ℝ} {p : ℕ} (hN : 1 ≤ ⌊c*p⌋₊) :
    moment ⌊c*p⌋₊ (high U Λ) ≤ budget c p ^ 4 := by
  apply (high_moment U hN).trans
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hN)))
  exact add_le_add_right (Real.log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)) _

theorem normalized {S : ℂ} {c D : ℝ} {p K : ℕ} {F G : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) (hp : 0 < p)
    (hf : F ≤ budget c p ^ 4) (hg : G ≤ budget c p ^ 4) (hg₀ : 0 ≤ G)
    (hs : ‖S‖^2 ≤ 2*(c*p/K)*F*(D*p*G)) :
    ‖S / (p:ℂ)‖^2 ≤ 2*c*D * (budget c p ^ 8 / K) := by
  rw [norm_div, Complex.norm_natCast, div_pow]
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans
  calc
    _ ≤ 2*(c*p/K)*budget c p ^ 4*(D*p*budget c p ^ 4)/(p:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity))
        (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [div_eq_iff (by positivity)]
      ring

theorem normalized_limit {c D : ℝ} (hc : 0 < c) (S : ℕ → ℂ)
    (hs : ∀ᶠ p : ℕ in atTop, ‖S p‖^2 ≤ D * (budget c p ^ 8 / scale p)) :
    Tendsto S atTop (𝓝 0) := by
  have h₁ := (budget_limit c hc 8).const_mul D
  rw [mul_zero] at h₁
  have h₂ := Real.continuous_sqrt.continuousAt.tendsto.comp h₁
  simp only [Function.comp_def, Real.sqrt_zero] at h₂
  apply squeeze_zero_norm' _ h₂
  filter_upwards [hs] with p hp
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hp)).mpr hp

end A211384Vaughan
