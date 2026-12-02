import OMAReductions.R_oeis_a290653_R1

namespace OMA.R_oeis_a290653_R1_H2_R1

open OMA.S_oeis_a290653

/-- The small cases controlled by the corner geometry of a planar dissection. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 11 → ¬ HasPerfectDissection n

/-- The remaining tile counts below the first perfect dissection. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → n < 15 → ¬ HasPerfectDissection n

theorem main : H1 → H2 → OMA.R_oeis_a290653_R1.H2 := by
  intro small rest n hn h15
  by_cases h : n ≤ 11
  · exact small n hn h
  · exact rest n (by omega) h15

end OMA.R_oeis_a290653_R1_H2_R1
