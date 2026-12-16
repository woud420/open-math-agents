import A211384APUpper

/-!
# Controlling the error in a weighted interval estimate
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

variable {A z k B : ℕ} {P M U V : Rows}

theorem log_small {x : ℝ} (hx : 10^37 ≤ x) : log x + 1 ≤ x/10^30 := by
  have h : 0<x := by linarith
  have h₀ := log_le_sub_one_of_pos (show 0<x/2^120 by positivity)
  rw [log_div (by linarith) (by positivity),log_pow] at h₀
  norm_num at h₀
  linarith [log_two_lt_d9]

theorem lower (C : Twist) (ha : 0<A) (hx : 10^37 ≤ z) (hz : z=30*A*k)
    (hP : divides A P) (hM : divides A M)
    (hs : B*A + size A M ≤ size A P)
    (hc : 3*coeff P + 3*coeff M + coeff U + coeff V ≤ 10^15) :
    921*(B:ℝ)*z ≤ 1000*(bill A k P - bill A k M + C.weights z U - C.weights z V) + z := by
  have hk : 0<k := Nat.pos_of_mul_pos_left (by rw [←hz]; omega : 0<30*A*k)
  have h₀ : (10:ℝ)^37≤z := by exact_mod_cast hx
  have h₁ := (abs_le.mp (plain_bound ha hk hz hP)).1
  have h₂ := (abs_le.mp (plain_bound ha hk hz hM)).2
  have h₃ := (abs_le.mp (C.weights_bound z U)).1
  have h₄ := (abs_le.mp (C.weights_bound z V)).2
  have h₅ : (B:ℝ)*A + size A M ≤ size A P := by exact_mod_cast hs
  have h₆ : 3*(coeff P:ℝ) + 3*coeff M + coeff U + coeff V ≤ 10^15 := by exact_mod_cast hc
  have h₇ := mul_le_mul_of_nonneg_right h₆ (show 0≤log z + 1 by have := log_natCast_nonneg z;linarith)
  have h₈ := log_small h₀
  have h₉ : (B:ℝ)*z = 30*B*A*k := by rw [hz];push_cast;ring
  have h₁₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅
    (le_trans (by norm_num) A211384SixthBand.rates.1)) (Nat.cast_nonneg (α:=ℝ) k)
  have h₁₁ := mul_le_mul_of_nonneg_right A211384SixthBand.rates.1
    (show 0 ≤ (B:ℝ)*A*k by positivity)
  rw [mul_assoc 921,h₉]
  linarith only [h₀,h₁,h₂,h₃,h₄,h₇,h₈,h₁₀,h₁₁,Nat.cast_nonneg (α:=ℝ) (coeff U),
    Nat.cast_nonneg (α:=ℝ) (coeff V)]

end A211384AP
#print axioms A211384AP.log_small
#print axioms A211384AP.lower
