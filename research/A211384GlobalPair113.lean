import A211384GlobalFiltered
import A211384GlobalPairCore

/-!
# At any bad step one of the two indices has a prime divisor larger than 113
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

theorem large_pair113 {n : ℕ} (hu : Bad n) : Large 113 n ∨ Large 113 (n-1) := by
  have h₀ : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
  have h₁ : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  by_cases h : 2∣n
  · exact (opposite113 oddClosedFast113 (by omega) h (by omega) (by omega) h₁.symm (by omega)).symm
  exact opposite113 oddClosedFast113 h (by omega) (by omega) (by omega) h₁ (.inl rfl)

#print axioms large_pair113
end A211384GreedyTable.Fifth
