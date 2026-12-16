import A211384APThreeData

/-!
# Checking both character signs at denominator changes from 0 through 499
-/
noncomputable section
namespace A211384AP.Three
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
theorem sample_0 : ∀ n : Fin 100,
    passes (5*(0+n.val)) && passes (6*(0+n.val)) := by decide +kernel

theorem sample_100 : ∀ n : Fin 100,
    passes (5*(100+n.val)) && passes (6*(100+n.val)) := by decide +kernel

theorem sample_200 : ∀ n : Fin 100,
    passes (5*(200+n.val)) && passes (6*(200+n.val)) := by decide +kernel

theorem sample_300 : ∀ n : Fin 100,
    passes (5*(300+n.val)) && passes (6*(300+n.val)) := by decide +kernel

theorem sample_400 : ∀ n : Fin 100,
    passes (5*(400+n.val)) && passes (6*(400+n.val)) := by decide +kernel

end A211384AP.Three
#print axioms A211384AP.Three.sample_0
