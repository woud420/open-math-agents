import A211384Reflect19Small49

/-!
# Sharp lower cutoffs for the power estimate

Holding the other cutoff fixed, neither 4 nor 70 in all_49_interval
can be lowered.
-/

namespace A211384Reflect19
open A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}



theorem sharp_y : (2*3)^49*a 13^20 < 13^49*a 3^20 := by
  rw [←table_eq 13 (by decide) (by decide),←table_eq 3 (by decide) (by decide)]
  decide +kernel

theorem sharp_x : (2*1)^49*a 69^20 < 69^49*a 1^20 := by
  rw [←table_eq 69 (by decide) (by decide),←table_eq 1 (by decide) (by decide)]
  decide +kernel

theorem sharp_cutoffs (h : ∀ x y, 0<y → y≤x → p≤y ∨ q≤x →
    x^49*a y^20 ≤ (2*y)^49*a x^20) : 4≤p ∧ 70≤q := by
  constructor
  · by_contra! hp
    exact sharp_y.not_ge (h 13 3 (by decide) (by decide) (.inl (by omega)))
  by_contra! hq
  exact sharp_x.not_ge (h 69 1 (by decide) (by decide) (.inr (by omega)))

end A211384Reflect19
#print axioms A211384Reflect19.sharp_cutoffs
