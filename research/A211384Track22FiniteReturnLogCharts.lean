import A211384Track22FiniteReturnLogRamp

/-!
# Prime tables for least prime below 512
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 5000000 in
theorem return_ramp_6 :
    ReturnRampTable 6 6 139 1 7 {67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139} := by
  unfold ReturnRampTable ReturnRamp returnGain
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem return_ramp_7 :
    ReturnRampTable 7 5 199 2 15 {131,137,139,149,151,157,163,167,173,179,181,191,193,197,199} := by
  unfold ReturnRampTable ReturnRamp returnGain
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem return_ramp_8 :
    ReturnRampTable 8 5 353 3 25 {257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353} := by
  unfold ReturnRampTable ReturnRamp returnGain
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.return_ramp_6
#print axioms A211384Rounding.return_ramp_7
#print axioms A211384Rounding.return_ramp_8
