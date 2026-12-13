import A211384TypeI

/-!
# The scale K and logarithmic losses

Choose K as the integer part of p^(1/20). The cutoff in Vaughan's
identity is K². Every fixed power of the logarithmic budget is o(K).
-/

noncomputable section
namespace A211384Vaughan
open Filter Topology ArithmeticFunction A211384Box
open scoped ArithmeticFunction.zeta

def scale (p : ℕ) : ℕ := ⌊(p:ℝ)^((20:ℝ)⁻¹)⌋₊

theorem scale_atTop : Tendsto scale atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by positivity : 0 < (20:ℝ)⁻¹)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem scale_pos : ∀ᶠ p : ℕ in atTop, 0 < scale p :=
  scale_atTop.eventually (eventually_gt_atTop 0)

private theorem root_pow (p : ℕ) : ((p:ℝ)^((20:ℝ)⁻¹))^20 = p := by
  simpa using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α:=ℝ) p) (by decide : 20 ≠ (0:ℕ))

theorem scale_le (p : ℕ) : scale p ^ 20 ≤ p := by
  have h : (scale p:ℝ) ≤ (p:ℝ)^((20:ℝ)⁻¹) := Nat.floor_le (by positivity)
  have h' := pow_le_pow_left₀ (by positivity) h 20
  rw [root_pow] at h'
  exact_mod_cast h'

theorem scale_upper {p : ℕ} (hp : 0 < scale p) : (p:ℝ) ≤ (2*(scale p:ℝ))^20 := by
  have h₁ : (p:ℝ)^((20:ℝ)⁻¹) < (scale p:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ : (1:ℝ) ≤ scale p := by exact_mod_cast hp
  calc
    _ = ((p:ℝ)^((20:ℝ)⁻¹))^20 := (root_pow p).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 20

theorem scale_real : Tendsto (fun p => (scale p:ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).comp scale_atTop

theorem cutoff (b : ℝ) (hb : 0 < b) : ∀ᶠ p : ℕ in atTop, scale p ^ 2 ≤ ⌊b*p⌋₊ := by
  filter_upwards [scale_pos, scale_real.eventually (eventually_ge_atTop (1/b))] with p hp hk
  apply Nat.le_floor
  rw [Nat.cast_pow]
  have h₁ : 1 ≤ b * scale p := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp hk
  have h₂ : (scale p:ℝ)^3 ≤ p := by
    exact_mod_cast (Nat.pow_le_pow_right hp (by decide : 3 ≤ 20)).trans (scale_le p)
  calc
    _ ≤ b * scale p * (scale p:ℝ)^2 := le_mul_of_one_le_left (by positivity) h₁
    _ = b * (scale p:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hb.le

theorem floor_pos (c : ℝ) (hc : 0 < c) : ∀ᶠ p : ℕ in atTop, 1 ≤ ⌊c*p⌋₊ := by
  filter_upwards [scale_pos, cutoff c hc] with p hp h
  exact (pow_pos hp 2).trans_le h

private theorem budget_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ p : ℕ in atTop, budget c p ≤ 22 * Real.log (scale p) := by
  filter_upwards [scale_pos, eventually_ge_atTop 1,
    scale_real.eventually (eventually_ge_atTop ((c+1)*2^20)),
    (Real.tendsto_log_atTop.comp scale_real).eventually (eventually_ge_atTop 1)]
    with p hk hp hc' hl
  change (c+1)*2^20 ≤ (scale p:ℝ) at hc'
  change 1 ≤ Real.log (scale p) at hl
  have h₁ : (⌊c*p⌋₊:ℝ) + 1 ≤ (scale p:ℝ)^21 := by
    calc
      _ ≤ (c+1)*p := by
        linarith [Nat.floor_le (by positivity : 0 ≤ c*p),
          show (1:ℝ) ≤ p by exact_mod_cast hp]
      _ ≤ (c+1)*(2*(scale p:ℝ))^20 := mul_le_mul_of_nonneg_left (scale_upper hk) (by positivity)
      _ = (c+1)*2^20 * (scale p:ℝ)^20 := by rw [mul_pow,mul_assoc]
      _ ≤ (scale p:ℝ)*(scale p:ℝ)^20 := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by ring
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow] at h₂
  unfold budget
  push_cast at h₂
  linarith

theorem budget_limit (c : ℝ) (hc : 0 < c) (n : ℕ) :
    Tendsto (fun p : ℕ => budget c p ^ n / (scale p:ℝ)) atTop (𝓝 0) := by
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp
    scale_real).const_mul ((22:ℝ)^n)
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards with p
    exact div_nonneg (pow_nonneg (budget_pos ..).le n) (by positivity)
  · filter_upwards [budget_le c hc] with p hp
    simp only [Function.comp_apply, one_mul, add_zero, ← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (budget_pos ..).le hp n) (by positivity)

theorem log_vanishes : Vanishes (fun p => scale p ^ 2) smallMu (fun _ => log) := by
  intro b c hb hc h hh
  have hz := (budget_limit c (hb.trans hc) 2).const_mul (typeIConstant b c h)
  rw [mul_zero] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [scale_pos] with p hp
  rw [← mul_div_assoc]
  exact log_bound hb hc hh hp (scale_le p)

theorem pair_vanishes : Vanishes (fun p => scale p ^ 2) smallPair (fun _ => ζ) := by
  intro b c hb hc h hh
  have hz := (budget_limit c (hb.trans hc) 2).const_mul (typeIConstant b c h)
  rw [mul_zero] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [scale_pos] with p hp
  rw [← mul_div_assoc]
  exact pair_bound hb hc hh hp (scale_le p)

end A211384Vaughan
