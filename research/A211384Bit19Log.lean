import A211384Bit19After
import A211384Dyn19Root

/-!
# A variable prime count of order m divided by log m
-/
noncomputable section
namespace A211384Bit19
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
variable {z m k : ℕ}

def costLog (m : ℕ) := Nat.log 2 m+6

theorem log_cost (hm : 0< m) (hz : m≤z) (hu : z≤18*m) :
    Real.log z ≤ costLog m := by
  have h₀ := Nat.lt_pow_succ_log_self (by decide : 1<2) m
  have h₁ : z≤2^costLog m := by
    rw [costLog,show Nat.log 2 m+6=Nat.log 2 m+1+5 by omega,pow_add]
    omega
  have h₂ : (z:ℝ)≤(2:ℝ)^costLog m := by exact_mod_cast h₁
  have h₃ := log_le_log (by exact_mod_cast hm.trans_le hz) h₂
  rw [log_pow] at h₃
  exact h₃.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9]))

theorem log_budget (hm : 0< m) (hz : m≤z) (hu : z≤18*m)
    (hk : 1000000*k*costLog m≤3*m) (hl : 3*m≤z) :
    k*log z ≤ (z:ℝ)/10^6 := by
  have h₀ := mul_le_mul_of_nonneg_left (log_cost hm hz hu) (Nat.cast_nonneg (α:=ℝ) k)
  have h₁ : (1000000:ℝ)*k*costLog m≤(z:ℝ) := by exact_mod_cast hk.trans hl
  linarith

end A211384Bit19
#print axioms A211384Bit19.log_cost
#print axioms A211384Bit19.log_budget
