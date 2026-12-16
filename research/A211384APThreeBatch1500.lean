import A211384APThreeData

/-!
# Checking both character signs at denominator changes from 1500 through 1899
-/
noncomputable section
namespace A211384AP.Three
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
theorem sample_1500 : ∀ n : Fin 100,
    passes (5*(1500+n.val)) := by decide +kernel

theorem sample_1600 : ∀ n : Fin 100,
    passes (5*(1600+n.val)) := by decide +kernel

theorem sample_1700 : ∀ n : Fin 100,
    passes (5*(1700+n.val)) := by decide +kernel

theorem sample_1800 : ∀ n : Fin 100,
    passes (5*(1800+n.val)) := by decide +kernel

end A211384AP.Three
#print axioms A211384AP.Three.sample_1500
