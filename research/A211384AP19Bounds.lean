import A211384AP19Sum
import A211384AP19Data

/-!
# Certified numerical hypotheses on the 292 weights
-/
noncomputable section
namespace A211384AP19
open A211384Band18 (base)
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

def common : ℕ := 295648845705068085790560000

set_option maxHeartbeats 500000000
set_option maxRecDepth 50000

theorem clean_data : clean data := by decide +kernel

def grid : List Row → Bool
  | [] => true
  | r::rs => decide (5∣r.d ∨ 6∣r.d) && grid rs

theorem fine : grid data := by decide +kernel

theorem bounds :
    bias data=shift ∧ bias data+totalCap data<base ∧ totalCap data≤18524000000 ∧
    divides common (posRows data) ∧ divides common (negRows data) ∧
    117810*common + A211384Short.size common (negRows data) ≤
      A211384Short.size common (posRows data) ∧
    3*coeff (posRows data) + 3*coeff (negRows data) + 2*offsetSum data ≤ 10^15 := by
  decide +kernel

end A211384AP19
#print axioms A211384AP19.clean_data
#print axioms A211384AP19.bounds
