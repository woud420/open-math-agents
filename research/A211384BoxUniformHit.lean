import A211384BoxCut
import A211384BoxBlock

/-!
# Uniform frequency hypothesis for growing prime boxes

The auxiliary scale k is of order p^(1/400). To find a fractional
part in an arc of radius comparable to 1/k², the geometric tail bound
for the Fejér kernel uses a fixed large multiple of k⁴ frequencies.
-/

noncomputable section
namespace A211384Box
open Filter Topology Finset Complex A211384Vaughan

def k (p : ℕ) := scale (scale p)

def Uniform : Prop :=
  ∀ b c : ℝ, 0 < b → b < c → ∀ A : ℕ, 0 < A → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ p : ℕ in atTop, ∀ h : ℤ, h ≠ 0 → |h| ≤ (A : ℤ)*(k p:ℤ)^4 →
      (k p:ℝ)^3 * ‖∑ t ∈ primes (b*k p) (c*k p) p,
        (weight p t : ℂ) * E (h * phase p t)‖ ≤ ε

theorem k_atTop : Tendsto k atTop atTop := scale_atTop.comp scale_atTop

theorem k_pos : ∀ᶠ p : ℕ in atTop, 0 < k p :=
  k_atTop.eventually (eventually_gt_atTop 0)

theorem k_le (p : ℕ) : k p ^ 20 ≤ scale p := scale_le _

theorem k_pow_le (p : ℕ) : k p ^ 400 ≤ p := by
  rw [show 400 = 20*20 by decide, pow_mul]
  exact (Nat.pow_le_pow_left (k_le p) 20).trans (scale_le p)

theorem k_upper {p : ℕ} (hk : 0 < k p) (hp : 0 < scale p) :
    (p:ℝ) ≤ (4*(k p:ℝ))^400 := by
  have h₁ := scale_upper hk
  change (scale p:ℝ) ≤ (2*(k p:ℝ))^20 at h₁
  have h₂ : 2 * (scale p:ℝ) ≤ (4 * (k p:ℝ))^20 := by
    apply (mul_le_mul_of_nonneg_left h₁ zero_le_two).trans
    rw [mul_pow,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [show 400 = 20*20 by decide, pow_mul]
  exact (scale_upper hp).trans (pow_le_pow_left₀ (by positivity) h₂ 20)

end A211384Box
