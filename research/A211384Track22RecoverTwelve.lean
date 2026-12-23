import A211384Track22RecoverClock

/-!
# A prime half successor restricts a recovery to four steps
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem width_four (hl : w ≤ 30) (hy : 12 ∣ y)
    (hr : y%60 ∈ ({0,12,36} : Finset ℕ))
    (hg : a (y+(w+1)) ≤ a y+2*w) : w ≤ 4 := by
  refine (clock_short hy hg).resolve_right ?_
  intro hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with h|h
  · have ht := aligned_growth (by omega : 15 ∣ y) (by omega : 15 ∣ y+15) (by omega)
    rw [clock_15] at ht
    have := gap (show y+15 ≤ y+(w+1) by omega)
    omega
  have h₀ := clock_dvd hy clock_12
  have h₁ := clock_dvd (by omega : 12 ∣ y+12) clock_12
  have ht : a y+48 ≤ a (y+12) := by
    rcases h with h|h
    · have h₂ := clock_dvd (by omega : 15 ∣ y+3) clock_15
      have h₃ := clock_dvd (by omega : 20 ∣ y+8) clock_20
      have h₄ := strict_index (show y < y+3 by omega)
      have h₅ := strict_index (show y+3 < y+8 by omega)
      have h₆ := strict_index (show y+8 < y+12 by omega)
      have ha : 8 ∣ a (y+3)-a y := by omega
      have hb : 14 ∣ a (y+8)-a (y+3) := by omega
      have hc : 6 ∣ a (y+8)-a y := by omega
      omega
    have h₂ := clock_dvd (by omega : 20 ∣ y+4) clock_20
    have h₃ := clock_dvd (by omega : 15 ∣ y+9) clock_15
    have h₄ := strict_index (show y < y+4 by omega)
    have h₅ := strict_index (show y+4 < y+9 by omega)
    have h₆ := strict_index (show y+9 < y+12 by omega)
    have ha : 6 ∣ a (y+4)-a y := by omega
    have hb : 14 ∣ a (y+9)-a (y+4) := by omega
    have hc : 8 ∣ a (y+9)-a y := by omega
    omega
  have := gap (show y+12 ≤ y+(w+1) by omega)
  omega

theorem Miss.twelve (h : Miss n p x w b) (hi : x.Prime) (hr : 2*r+1 = x)
    (hp : (r+1).Prime) (hx : 13 ≤ x) :
    2 ≤ w ∧ w ≤ 4 ∧ 12 ∣ x-1 := by
  obtain ⟨hh,ht⟩ := half_start hi hp hr hx
  exact ⟨(h.prime_first (by omega) hi).1,
    width_four h.cutoff.2 hh ht (triple_gap h hi (by omega) rfl),hh⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.width_four
#print axioms A211384Rounding.LastFall.Miss.twelve
