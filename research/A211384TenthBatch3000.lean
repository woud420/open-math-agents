import A211384TenthData

/-!
# Bounds on the combined weight at quotient changes from 3000 to 3499
-/
noncomputable section
namespace A211384Tenth
open A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem sample_3000 : ∀ j : Fin 250, passes (9*(3000+j.val)) && passes (10*(3000+j.val)) := by
  decide +kernel

theorem sample_3250 : ∀ j : Fin 250, passes (9*(3250+j.val)) := by
  decide +kernel

end A211384Tenth
#print axioms A211384Tenth.sample_3000
