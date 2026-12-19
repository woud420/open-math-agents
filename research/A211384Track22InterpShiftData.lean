import A211384Track22InterpShiftSemi

/-!
# A finite certificate for the doubling quotient through 233
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem shift_data :
    12*a 29≤a 58 ∧ 12*a 30≤a 60 ∧ 12*a 31≤a 62 ∧ 12*a 33≤a 64 ∧
    12*a 34≤a 68 ∧ 12*a 37≤a 70 ∧ 12*a 38≤a 76 ∧ 12*a 47≤a 78 ∧
    12*a 55≤a 96 ∧ 12*a 63≤a 112 ∧ 12*a 71≤a 128 ∧ 12*a 99≤a 144 ∧
    12*a 129≤a 200 ∧ 12*a 161≤a 260 ∧ 12*a 233≤a 324 ∧ 11*a 28*a 28<a 193 ∧
    484*a 92<a 276 ∧ 484*a 104<a 312 := by
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.shift_data
