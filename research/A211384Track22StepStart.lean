import A211384Track22StepPitch

/-!
# A finite prefix of doubling inequalities and one odd scaling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem step_samples :
    5*a 20≤a 38 ∧ 5*a 21≤a 42 ∧ 5*a 22≤a 44 ∧ 5*a 26≤a 46 ∧
    5*a 32≤a 54 ∧ 5*a 44≤a 66 ∧ 5*a 60≤a 90 ∧
    5*a 79≤a 122 ∧ 5*a 129≤a 160 ∧
    48*a 26<a 78 := by
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.step_samples
