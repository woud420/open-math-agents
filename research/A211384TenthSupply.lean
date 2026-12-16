import A211384TenthEdge

/-!
# An effective lower bound on the interval from z/10 to z/9
-/
noncomputable section
namespace A211384Tenth
open A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem supply {z : ℕ} (hx : 10^37 ≤ z) (hd : 427744158668401096385610626880000 ∣ z) :
    (z:ℝ) ≤ 10000*(ψ (z/9:ℕ)-ψ (z/10:ℕ)) := by
  obtain ⟨k,hk⟩ := hd
  have hz : z=30*base*k := hk
  have hl := (main_estimate hx hz).trans (bill_cost hz)
  have ha : (10:ℝ)^28 ≤ (z/31500:ℕ) := by exact_mod_cast (show 10^28 ≤ z/31500 by omega)
  have h₁ := psi_le (show (1:ℝ)≤(z/31500:ℕ) by linarith)
  have h₂ := A211384SixthBand.light ha le_rfl
  have h₃ : 31500*((z/31500:ℕ):ℝ) ≤ z := by exact_mod_cast (show 31500*(z/31500) ≤ z by omega)
  have h₄ := mul_le_mul_of_nonneg_left A211384EdgeBertrand.log_four
    (Nat.cast_nonneg (α:=ℝ) (z/31500))
  linarith only [hl,ha,h₁,h₂.2,h₃,h₄]

end A211384Tenth
#print axioms A211384Tenth.supply
