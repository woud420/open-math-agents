import A211384BoxBudget

/-!
# Uniform estimate for the von Mangoldt sum

After multiplying by x³, the type I estimate costs x¹². The squared
type II estimate costs x¹⁶. The denominator K is at least x²⁰.
-/

noncomputable section
namespace A211384Vaughan
open Finset Filter Topology ArithmeticFunction A211384Box
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 1800000

theorem uniform_I {c B x y z : ℝ} {p K : ℕ} (hx : 1 ≤ x) (hk : x^20 ≤ K)
    (hB : 0 ≤ B) (hy : y ≤ B*x^9) (hz : z ≤ y * budget (c*x) p ^ 2 / K) :
    x^3*z ≤ B*(budget (c*x) p ^ 2 / x) := by
  have hx' : 0 < x := by linarith
  have hk' : (0:ℝ) < K := (pow_pos hx' 20).trans_le hk
  calc
    _ ≤ x^3 * (B*x^9 * budget (c*x) p ^ 2 / K) := by
      apply mul_le_mul_of_nonneg_left (hz.trans _) (by positivity)
      gcongr
    _ ≤ _ := by
      field_simp
      have h₁ := (pow_le_pow_right₀ hx (by decide : 13 ≤ 20)).trans hk
      linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ B*budget (x*c) p^2 by positivity)]

theorem uniform_II {c B x y z : ℝ} {p K : ℕ} (hc : 0 < c)
    (hx : 1 ≤ x) (hk : x^20 ≤ K) (hB : 0 ≤ B) (hy : y ≤ B*x^9)
    (hz : z^2 ≤ 2*(c*x)*(c*x+2*y)*(budget (c*x) p ^ 8 / K)) :
    (x^3*z)^2 ≤ 2*c*(c+2*B)*(budget (c*x) p ^ 8 / x) := by
  have hx' : 0 < x := by linarith
  have hk' : (0:ℝ) < K := (pow_pos hx' 20).trans_le hk
  have h₁ : c*x+2*y ≤ (c+2*B)*x^9 := by
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide)) hc.le)
      (mul_le_mul_of_nonneg_left hy zero_le_two)
  calc
    _ ≤ (x^3)^2 * (2*(c*x)*((c+2*B)*x^9)*(budget (c*x) p ^ 8 / K)) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left (hz.trans _) (sq_nonneg _)
      have hb := budget_pos (c*x) p
      gcongr
    _ ≤ _ := by
      field_simp
      have h₂ := (pow_le_pow_right₀ hx (by decide : 17 ≤ 20)).trans hk
      linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ budget (x*c) p^8 by positivity)]

theorem wave_scaled {b c A x ε : ℝ} {p K : ℕ} {h : ℤ} (hb : 0 < b) (hc : b < c)
    (hx : 1 ≤ x) (hf : |(h:ℝ)| ≤ A*x^4) (hh : h ≠ 0) (hK : 0 < K) (hp : K^20 ≤ p)
    (hk : x^20 ≤ K) (hs : K^2 ≤ ⌊b*x*p⌋₊) (hε : 0 < ε)
    (hu : envelopeC b c A * (budget (c*x) p ^ 2 / x) ≤ ε)
    (hv : 2*c*(c+2*envelopeC b c A)*(budget (c*x) p ^ 8 / x) ≤ ε^2) :
    x^3*‖wave (b*x) (c*x) h p Λ‖ ≤ 4*ε := by
  have hx' : 0 < x := by linarith
  have hb' := mul_pos hb hx'
  have hc' := mul_lt_mul_of_pos_right hc hx'
  have hN := (show 1 ≤ K^2 from pow_pos hK 2).trans
    (hs.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hc'.le (Nat.cast_nonneg p))))
  obtain ⟨ht,ht'⟩ := control_C hb hc hx hf
  have hB := nonneg_of_mul_nonneg_left ((typeIConstant_nonneg hb' hc' h).trans ht)
    (pow_pos hx' 9)
  have h₁ := (uniform_I hx hk hB ht (log_bound hb' hc' hh hK hp)).trans hu
  have h₂ := (uniform_I hx hk hB ht (pair_bound hb' hc' hh hK hp)).trans hu
  have bound (δ : ℕ) (f g : ℕ → ℝ) (h₁ : moment ⌊c*x*p⌋₊ f ≤ budget (c*x) p ^ 4)
      (h₂ : moment ⌊c*x*p⌋₊ g ≤ budget (c*x) p ^ 4) :
      x^3 * ‖triangle (b*x) (c*x) h p K δ f g‖ ≤ ε := by
    have h₃ := (uniform_II (hb.trans hc) hx hk hB ht'
      (triangle_bound hb' hc' hh hK hp δ h₁ h₂)).trans hv
    nlinarith only [h₃,hε]
  have h₃ := bound 0 _ _ (longMu_budget (K^2) hN) (high_budget (K^2) hN)
  have h₄ := bound 1 _ _ (high_budget (K^2) hN) (longMu_budget (K^2) hN)
  rw [wave_split _ _ hs,wave_mul,wave_mul,wave_mul,long_split]
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans (add_le_add (norm_sub_le ..) (norm_add_le ..))) (by positivity)).trans ?_
  linarith only [h₁,h₂,h₃,h₄]

end A211384Vaughan
