import A211384DilationSixthCheb

/-!
# Iterating the A211384TightCheb bound at a lower threshold
-/
noncomputable section
namespace A211384SixthBand
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 3500000

theorem theta_error {x : ℝ} (hx : 10^28 ≤ x) :
    Real.log (x+2) + 2 * Real.sqrt x * Real.log x ≤ x / 500000 := by
  have h₀ : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 10^28).trans hx
  have hx₀ : 0 < x := by linarith
  let y := x^((4:ℝ)⁻¹)
  have hy : y^4 = x := by
    simpa [y] using Real.rpow_inv_natCast_pow hx₀.le (by decide : 4≠0)
  have hy₀ : 10^7 ≤ y := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by unfold y; positivity)
    rw [hy,←pow_mul]
    exact hx
  have ht : Real.log x ≤ 4*y := by
    have h := Real.log_le_rpow_div hx₀.le (by norm_num : 0 < (4:ℝ)⁻¹)
    rwa [div_inv_eq_mul,mul_comm] at h
  have hl := Real.log_le_log (by positivity : 0 < x+2) (by linarith : x+2 ≤ 3*x)
  rw [Real.log_mul (by norm_num) hx₀.ne'] at hl
  have hr : Real.sqrt x = y^2 := by rw [←hy,show y^4=(y^2)^2 by ring,
    Real.sqrt_sq (by positivity)]
  rw [hr]
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*y^2 by positivity)
  have hy₁ : 1 ≤ y := (by norm_num : (1:ℝ) ≤ 10^7).trans hy₀
  have hs := mul_le_mul_of_nonneg_right hy₀ (show 0 ≤ y^3 by unfold y; positivity)
  linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ)),ht,he,
    le_self_pow₀ hy₁ (by decide : 3≠0),hy₁,hs,hy]


theorem light {x y : ℝ} (hx : 10^28 ≤ x) (hy : x ≤ y) :
    log x + 1 ≤ y/10^5 ∧ 2 * √x * log x ≤ y/10^5 := by
  have h₀ : 1 ≤ x := (by norm_num : (1:ℝ)≤10^28).trans hx
  have h := theta_error hx
  have h₁ : log x ≤ log (x+2) := log_le_log (by linarith) (by linarith)
  have h₂ : 0 ≤ 2 * √x * log x := mul_nonneg (by positivity) (log_nonneg h₀)
  have h₃ := log_nonneg h₀
  constructor <;> linarith

private theorem upper_step (i j n : ℕ) (hn : 28≤n) (hi : i ≤ 1400)
    (hj : 1000*790 + 267*i ≤ 1000*j) (hi' : 1000≤ i)
    (h : ∀ {x : ℝ}, 10^n ≤ x → ψ x ≤ i/1000*x)
    {x : ℝ} (hx : 10^(n+1) ≤ x) : ψ x ≤ j/1000*x := by
  have h₀ : (10:ℝ)^28 ≤ 10^n := pow_le_pow_right₀ (by norm_num) hn
  rw [pow_succ] at hx
  let m := ⌊x/210⌋₊+1
  have hx₀ : 0 < x := by linarith
  have h₁ : x ≤ 210*(m:ℝ) := by
    have hm := Nat.lt_floor_add_one (x/210)
    unfold m
    push_cast
    linarith
  have h₂ : 210*(m:ℝ) ≤ x+210 := by
    have hm := Nat.floor_le (show 0≤x/210 by positivity)
    unfold m
    push_cast
    linarith
  have hm₀ : 0 < m := Nat.succ_pos _
  have h₃ := h (x:=35*m) (by linarith)
  have h₄ := h (x:=21*m) (by linarith)
  have h₅ := (weight_error hm₀).1.trans (cheb m).1
  have h₆ := (weight_error (Nat.mul_pos (by decide : 0<7) hm₀)).2
  have h₇ := psi_mono (show x ≤ ↑(30*(7*m):ℕ) by push_cast;linarith)
  have h₈ := sharpen m
  have h₉ := (light (x:=210*m) (y:=2*x) (by linarith) (by linarith)).1
  have h₁₀ := (light (x:=30*m) (y:=2*x) (by linarith) (by linarith)).1
  have hs : 1000*790 + 267*(i:ℝ) ≤ 1000*j := by exact_mod_cast hj
  have hi₀ : (1000:ℝ)≤ i := by exact_mod_cast hi'
  have hi₁ : (i:ℝ)≤1400 := by exact_mod_cast hi
  push_cast at h₅ h₆ h₇ h₈
  rw [show (5:ℝ)*(7*m)=35*m by ring,show (3:ℝ)*(7*m)=21*m by ring] at h₈
  rw [show (30:ℝ)*(7*m)=210*m by ring] at h₆ h₇ h₈
  linarith only [h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₀,hx,h₂,
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_right hi₀ hx₀.le,hi₁,mul_le_mul_of_nonneg_right hs hx₀.le,
    mul_le_mul_of_nonneg_right rates.2 (Nat.cast_nonneg (α:=ℝ) m)]

theorem upper {x : ℝ} (hx : 10^33 ≤ x) : ψ x ≤ 1079/1000*x := by
  have h₀ {x : ℝ} (hx : 10^28 ≤ x) : ψ x ≤ (1400:ℝ)/1000*x := by
    have h₁ := psi_le (show 1≤x by linarith)
    have h₂ : log 4 ≤ 139/100 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
      norm_num
      linarith [log_two_lt_d9]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by linarith : 0≤x),
      (light hx le_rfl).2,hx]
  have h₁ := @upper_step 1400 1164 28 (by decide) (by decide) (by decide) (by decide) @h₀
  have h₂ := @upper_step 1164 1101 29 (by decide) (by decide) (by decide) (by decide) h₁
  have h₃ := @upper_step 1101 1084 30 (by decide) (by decide) (by decide) (by decide) h₂
  have h₄ := @upper_step 1084 1080 31 (by decide) (by decide) (by decide) (by decide) h₃
  have h₅ := @upper_step 1080 1079 32 (by decide) (by decide) (by decide) (by decide) h₄
  simpa only [Nat.cast_ofNat] using h₅ hx

end A211384SixthBand
#print axioms A211384SixthBand.upper
#print axioms A211384SixthBand.light
