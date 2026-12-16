import A211384TenthData

/-!
# Bounds on the combined weight at quotient changes from 2000 to 2999
-/
noncomputable section
namespace A211384Tenth
open A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem sample_2000 : ∀ j : Fin 250, passes (9*(2000+j.val)) && passes (10*(2000+j.val)) := by
  decide +kernel

theorem sample_2250 : ∀ j : Fin 250, passes (9*(2250+j.val)) && passes (10*(2250+j.val)) := by
  decide +kernel

theorem sample_2500 : ∀ j : Fin 250, passes (9*(2500+j.val)) && passes (10*(2500+j.val)) := by
  decide +kernel

theorem sample_2750 : ∀ j : Fin 250, passes (9*(2750+j.val)) && passes (10*(2750+j.val)) := by
  decide +kernel

end A211384Tenth
#print axioms A211384Tenth.sample_2000
