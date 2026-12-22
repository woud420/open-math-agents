import A211384Track22Quotients
import Mathlib.Data.Nat.Log

/-!
# A fixed tripling quotient and discrete powers
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

set_option maxRecDepth 45000 in
set_option maxHeartbeats 7000000 in
theorem sample_three :
    a (3^4) = 17760 ∧ a (3^5) = 3818400 := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
theorem sample_two :
    a (2^5) = 360 ∧ a (2^6) = 5040 := by
  decide +kernel

theorem three_step : Q 3 (3^4) = 215 := by
  rw [Q,←Nat.pow_succ',sample_three.2,sample_three.1]

theorem two_step : Q 2 (2^5) = 14 := by
  rw [Q,←Nat.pow_succ',sample_two.2,sample_two.1]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.sample_three
#print axioms A211384Rounding.LastFall.sample_two
#print axioms A211384Rounding.LastFall.three_step
#print axioms A211384Rounding.LastFall.two_step
