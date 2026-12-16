import A211384TenthData

/-!
# Bounds on the combined weight at quotient changes from 1000 to 1999
-/
noncomputable section
namespace A211384Tenth
open A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem sample_1000 : ∀ j : Fin 250, passes (9*(1000+j.val)) && passes (10*(1000+j.val)) := by
  decide +kernel

theorem sample_1250 : ∀ j : Fin 250, passes (9*(1250+j.val)) && passes (10*(1250+j.val)) := by
  decide +kernel

theorem sample_1500 : ∀ j : Fin 250, passes (9*(1500+j.val)) && passes (10*(1500+j.val)) := by
  decide +kernel

theorem sample_1750 : ∀ j : Fin 250, passes (9*(1750+j.val)) && passes (10*(1750+j.val)) := by
  decide +kernel

end A211384Tenth
#print axioms A211384Tenth.sample_1000
