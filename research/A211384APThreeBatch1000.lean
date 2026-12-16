import A211384APThreeData

/-!
# Checking both character signs at denominator changes from 1000 through 1499
-/
noncomputable section
namespace A211384AP.Three
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
theorem sample_1000 : ∀ n : Fin 100,
    passes (5*(1000+n.val)) && passes (6*(1000+n.val)) := by decide +kernel

theorem sample_1100 : ∀ n : Fin 100,
    passes (5*(1100+n.val)) && passes (6*(1100+n.val)) := by decide +kernel

theorem sample_1200 : ∀ n : Fin 100,
    passes (5*(1200+n.val)) && passes (6*(1200+n.val)) := by decide +kernel

theorem sample_1300 : ∀ n : Fin 100,
    passes (5*(1300+n.val)) && passes (6*(1300+n.val)) := by decide +kernel

theorem sample_1400 : ∀ n : Fin 100,
    passes (5*(1400+n.val)) && passes (6*(1400+n.val)) := by decide +kernel

end A211384AP.Three
#print axioms A211384AP.Three.sample_1000
