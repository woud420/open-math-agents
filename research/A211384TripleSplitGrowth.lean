import A211384TripleSplit

/-!
# A ninth-power estimate from earlier doubling quotients
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace AnyJump
open A211384GrowthTriple
variable {p m N : ℕ}

/-- Doubling strictly below N can be iterated without a loss at odd exponents. -/
theorem ninth (he : ¬Decrease N) (hp : 2 < p) (hm : 500 ≤ m) (hl : p*m ≤ N) :
    (p+1)^9 * a m < 19683 * a (p*m) := by
  induction p using Nat.strong_induction_on generalizing m with
  | h p ih =>
    have h₂ := Nat.mul_lt_mul_of_pos_right hp (show 0 < m by omega)
    have h₀ := Nat.mul_le_mul_right (a m) (double_floor (small he) hm (h₂.trans_le hl))
    rw [←mult_eq] at h₀
    by_cases h : p≤5
    · have h₁ := increasing h₂
      have h₃ := Nat.mul_le_mul_right (a m)
        (Nat.pow_le_pow_left (show p+1≤6 by omega) 9)
      norm_num at h₃
      omega
    let t := p/2
    have ht : 2 < t := by unfold t;omega
    have hu : t*(2*m) ≤ p*m := by
      rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by unfold t;omega)
    have h₁ := @ih t (by unfold t;omega) (2*m) ht (by omega) (hu.trans hl)
    have h₃ := Nat.pow_le_pow_left (show p+1 ≤ 2*(t+1) by unfold t;omega) 9
    rw [mul_pow] at h₃
    calc
      _ ≤ (2^9*(t+1)^9)*a m := Nat.mul_le_mul_right _ h₃
      _ = (t+1)^9*(512*a m) := by ring
      _ ≤ (t+1)^9*a (2*m) := Nat.mul_le_mul_left _ h₀
      _ < 19683*a (t*(2*m)) := h₁
      _ ≤ _ := Nat.mul_le_mul_left _ (increasing.monotone hu)

end AnyJump

end A211384Short
#print axioms A211384Short.AnyJump.ninth
