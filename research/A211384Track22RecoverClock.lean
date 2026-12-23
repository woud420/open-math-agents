import A211384Track22RecoverResidue

/-!
# Small fixed moduli force lower bounds across the first twelve positions
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem clock_dvd (hh : d ∣ i) (ha : a d = c) : c ∣ a i := ha ▸ divides hh

theorem clock_2 : a 2 = 3 := by
  rw [←table_sound 2 (by decide) (by decide)]
  decide +kernel

theorem clock_3 : a 3 = 4 := by
  rw [←table_sound 3 (by decide) (by decide)]
  decide +kernel

theorem clock_4 : a 4 = 6 := by
  rw [←table_sound 4 (by decide) (by decide)]
  decide +kernel

theorem clock_6 : a 6 = 12 := by
  rw [←table_sound 6 (by decide) (by decide)]
  decide +kernel

theorem clock_12 : a 12 = 24 := by
  rw [←table_sound 12 (by decide) (by decide)]
  decide +kernel

theorem clock_15 : a 15 = 56 := by
  rw [←table_sound 15 (by decide) (by decide)]
  decide +kernel

theorem clock_20 : a 20 = 126 := by
  rw [←table_sound 20 (by decide) (by decide)]
  decide +kernel

theorem clock_twelve (hy : 12 ∣ y) :
    a y+12 ≤ a (y+6) ∧ a y+18 ≤ a (y+8) ∧ a y+24 ≤ a (y+12) ∧
    a y+27 ≤ a (y+14) := by
  have h₁ := aligned_growth (by omega : 6 ∣ y) (by omega : 6 ∣ y+6) (by omega)
  have h₂ := aligned_growth (by omega : 12 ∣ y) (by omega : 12 ∣ y+12) (by omega)
  have h₃ := clock_dvd (by omega : 4 ∣ y+8) clock_4
  have h₄ := clock_dvd hy clock_12
  have h₅ := clock_dvd (by omega : 2 ∣ y+14) clock_2
  have h₆ := strict_index (show y+6 < y+8 by omega)
  have h₇ := strict_index (show y+12 < y+14 by omega)
  rw [clock_6] at h₁
  rw [clock_12] at h₂
  omega

theorem clock_short (hy : 12 ∣ y) (hg : a (y+(w+1)) ≤ a y+2*w) :
    w ≤ 4 ∨ 14 ≤ w := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := clock_twelve hy
  by_contra! he
  by_cases hh : w < 7
  · have := gap (show y+6 ≤ y+(w+1) by omega)
    omega
  by_cases hi : w < 11
  · have := gap (show y+8 ≤ y+(w+1) by omega)
    omega
  by_cases hj : w < 13
  · have := gap (show y+12 ≤ y+(w+1) by omega)
    omega
  have := gap (show y+14 ≤ y+(w+1) by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.clock_dvd
#print axioms A211384Rounding.LastFall.clock_2
#print axioms A211384Rounding.LastFall.clock_3
#print axioms A211384Rounding.LastFall.clock_4
#print axioms A211384Rounding.LastFall.clock_6
#print axioms A211384Rounding.LastFall.clock_12
#print axioms A211384Rounding.LastFall.clock_15
#print axioms A211384Rounding.LastFall.clock_20
#print axioms A211384Rounding.LastFall.clock_twelve
#print axioms A211384Rounding.LastFall.clock_short
