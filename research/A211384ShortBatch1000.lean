import A211384ShortData

/-!
# Bounds on the combined weight at quotient changes from 1000 to 1999
-/
noncomputable section
namespace A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem sample_1000 : ∀ j : Fin 250, passes (17*(1000+j.val)) && passes (19*(1000+j.val)) := by
  decide +kernel

theorem sample_1250 : ∀ j : Fin 250, passes (17*(1250+j.val)) && passes (19*(1250+j.val)) := by
  decide +kernel

theorem sample_1500 : ∀ j : Fin 250, passes (17*(1500+j.val)) && passes (19*(1500+j.val)) := by
  decide +kernel

theorem sample_1750 : ∀ j : Fin 250, passes (17*(1750+j.val)) && passes (19*(1750+j.val)) := by
  decide +kernel

end A211384Short
#print axioms A211384Short.sample_1000
