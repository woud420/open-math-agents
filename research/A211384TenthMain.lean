import A211384TenthWeigh
import A211384TenthData

/-!
# A lower bound on the weighted combination
-/
noncomputable section
namespace A211384Tenth
open A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem main_estimate {z k : ℕ} (hx : 10^37 ≤ z) (hz : z=30*base*k) :
    25*(z:ℝ) ≤ bill base k plus - bill base k minus := by
  have hb : 0 < base := by decide
  have hk : 0 < k := by
    have h : 0 < 30*base*k := by rw [←hz]; exact lt_of_lt_of_le (by decide) hx
    exact Nat.pos_of_mul_pos_left h
  have hp := (abs_le.mp (bill_control hb hk hz good.1)).1
  have hq := (abs_le.mp (bill_control hb hk hz good.2)).2
  have hc : 29*(base:ℝ)+size base minus ≤ size base plus := by exact_mod_cast totals.2.2
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (le_trans (by norm_num) A211384SixthBand.rates.1)) (Nat.cast_nonneg (α:=ℝ) k)
  have h₂ := mul_le_mul_of_nonneg_right A211384SixthBand.rates.1
    (show 0 ≤ (base:ℝ)*k by positivity)
  have h₃ : (z:ℝ)=30*base*k := by exact_mod_cast hz
  have h₄ : (10:ℝ)^37≤z := by exact_mod_cast hx
  have h₅ := A211384SixthBand.cheaplog (x:=z) (by linarith)
  rw [totals.1,Nat.cast_ofNat] at hp
  rw [totals.2.1,Nat.cast_ofNat] at hq
  linarith only [hp,hq,h₁,h₂,h₃,h₄,h₅]

end A211384Tenth
#print axioms A211384Tenth.main_estimate
