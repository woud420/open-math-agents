import A211384APThreeData

/-!
# Checking both character signs at denominator changes from 500 through 999
-/
noncomputable section
namespace A211384AP.Three
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
theorem sample_500 : ∀ n : Fin 100,
    passes (5*(500+n.val)) && passes (6*(500+n.val)) := by decide +kernel

theorem sample_600 : ∀ n : Fin 100,
    passes (5*(600+n.val)) && passes (6*(600+n.val)) := by decide +kernel

theorem sample_700 : ∀ n : Fin 100,
    passes (5*(700+n.val)) && passes (6*(700+n.val)) := by decide +kernel

theorem sample_800 : ∀ n : Fin 100,
    passes (5*(800+n.val)) && passes (6*(800+n.val)) := by decide +kernel

theorem sample_900 : ∀ n : Fin 100,
    passes (5*(900+n.val)) && passes (6*(900+n.val)) := by decide +kernel

end A211384AP.Three
#print axioms A211384AP.Three.sample_500
