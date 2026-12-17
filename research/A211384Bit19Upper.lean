import A211384DilationSixthUpper

/-!
# The penultimate Chebyshev estimate at ten to the thirty-second power
-/
noncomputable section
namespace A211384Bit19
open A211384SixthBand
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 3500000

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

theorem upper32 {x : ℝ} (hx : 10^32 ≤ x) : ψ x ≤ 1080/1000*x := by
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
  simpa only [Nat.cast_ofNat] using h₄ hx

end A211384Bit19
#print axioms A211384Bit19.upper32
