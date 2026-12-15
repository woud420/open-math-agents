import A211384GlobalOddSupport
import A211384GlobalNeighbour

/-!
# A prime above 71 divides one of the two consecutive indices at every bad step
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem opposite71 {o e : ℕ} (ho : ¬2∣o) (he : 2∣e)
    (ho' : 5000000≤o) (he' : 5000000≤e) (ha : (a o).Coprime (a e))
    (hi : e=o-1 ∨ e=o+1) : Large 71 o ∨ Large 71 e := by
  by_cases hg : 2∣a e
  · by_cases hs : Smooth 71 o
    · right
      have h : (a o).Coprime 6 := by
        rw [show 6=2*3 by decide]
        exact (ha.of_dvd_right hg).mul_right (ha.of_dvd_right (even_three he))
      obtain ⟨k,hk,hm⟩ := tower71 ho' ho hs h
      rcases hi with h'|h' <;> rw [h',hm]
      · exact large_sub71 hk
      exact large_add71 hk
    exact .inl (large_iff.mpr hs)
  exact .inr (large_weaken (by decide : 71≤131)
    (even_large he (by omega) (Nat.prime_two.coprime_iff_not_dvd.mpr hg).symm).2)

theorem large_pair71 {n : ℕ} (hu : Bad n) : Large 71 n ∨ Large 71 (n-1) := by
  have h₀ : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
  have h₁ : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  by_cases h : 2∣n
  · exact (opposite71 (by omega) h (by omega) (by omega) h₁.symm (by omega)).symm
  exact opposite71 h (by omega) (by omega) (by omega) h₁ (.inl rfl)

#print axioms large_pair71
end A211384GreedyTable.Fifth
