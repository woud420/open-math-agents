import A211384TenthData

/-!
# Bounds on the combined weight at quotient changes from 0 to 999
-/
noncomputable section
namespace A211384Tenth
open A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem sample_0 : ∀ j : Fin 250, passes (9*(0+j.val)) && passes (10*(0+j.val)) := by
  decide +kernel

theorem sample_250 : ∀ j : Fin 250, passes (9*(250+j.val)) && passes (10*(250+j.val)) := by
  decide +kernel

theorem sample_500 : ∀ j : Fin 250, passes (9*(500+j.val)) && passes (10*(500+j.val)) := by
  decide +kernel

theorem sample_750 : ∀ j : Fin 250, passes (9*(750+j.val)) && passes (10*(750+j.val)) := by
  decide +kernel

end A211384Tenth
#print axioms A211384Tenth.sample_0
