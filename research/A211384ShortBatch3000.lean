import A211384ShortData

/-!
# Bounds on the combined weight at quotient changes from 3000 to 3999
-/
noncomputable section
namespace A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem sample_3000 : ∀ j : Fin 250, passes (17*(3000+j.val)) && passes (19*(3000+j.val)) := by
  decide +kernel

theorem sample_3250 : ∀ j : Fin 250, passes (17*(3250+j.val)) && passes (19*(3250+j.val)) := by
  decide +kernel

theorem sample_3500 : ∀ j : Fin 250, passes (17*(3500+j.val)) && passes (19*(3500+j.val)) := by
  decide +kernel

theorem sample_3750 : ∀ j : Fin 250, passes (17*(3750+j.val)) := by
  decide +kernel

end A211384Short
#print axioms A211384Short.sample_3000
