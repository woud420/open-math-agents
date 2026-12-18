import A211384Track20FirstCrossBound

/-!
# Three doubling intervals through the entire half table
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19

private theorem band_cap (hx : 0<x) (hy : y≤2500000)
    (hl : x≤z) (hr : z≤y)
    (hv : readTerm (2*y)≠0)
    (hc : readTerm (2*y)≤2^1000*table5 x) :
    mult 2 z≤2^1000 := by
  rw [readTerm_eq (by omega) (by omega) hv,table_eq _ hx (by omega)] at hc
  have ht := (increasing.monotone (Nat.mul_le_mul_left 2 hr)).trans
    (hc.trans (Nat.mul_le_mul_left _ (increasing.monotone hl)))
  rw [mult_eq 2 z] at ht
  exact Nat.le_of_mul_le_mul_right ht (pos _ (by omega))

theorem binary_high_cap (hz : 1≤z) (hu : z≤2500000) : mult 2 z≤2^1000 := by
  by_cases h : z≤582500
  · exact band_cap (by decide : 0<1) (by decide : 582500≤2500000) hz h (by decide +kernel) (by decide +kernel)
  by_cases h' : z≤1724500
  · exact band_cap (by decide : 0<582501) (by decide : 1724500≤2500000) (by omega) h'
      (by decide +kernel) (by decide +kernel)
  exact band_cap (by decide : 0<1724501) (by decide : 2500000≤2500000) (by omega) hu
    (by decide +kernel) (by decide +kernel)

end A211384Track20
#print axioms A211384Track20.binary_high_cap
