import A211384Track22StepLoss

/-!
# Short tables for the next doubling threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem step_six_data :
    6*a 23≤a 46 ∧ 6*a 24≤a 48 ∧ 6*a 25≤a 50 ∧ 6*a 27≤a 52 ∧
    6*a 35≤a 56 ∧ 6*a 50≤a 72 ∧ 6*a 69≤a 102 ∧ 6*a 110≤a 140 ∧
    6*a 152≤a 222 ∧ 6*a 216≤a 306 ∧ 100*a 36<a 108 := by
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.step_six_data
