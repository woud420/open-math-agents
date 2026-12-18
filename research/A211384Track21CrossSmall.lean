import A211384Track21CrossGeneral

/-!
# Uniform power bounds at every odd prime scale through 181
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

theorem TopBase.cross_small (h : TopBase p q z) (hc : CrossLast p q z 1 d)
    (hp : 3≤p) (hq : p≤q) (hs : p≤181) : d^2≤z^3 := by
  have hz : 120890≤z ∧ (2*p)^2≤z := by
    by_cases hh : p=3
    · subst p
      have := h.ternary_floor
      omega
    have h₀ := h.hp.eq_two_or_odd
    have h₁ := h.toFirst.five_floor (by omega) hq
    have h₂ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hs) 2
    omega
  have h₅ : a (16*181)≤2^122 := by
    rw [←table_eq _ (by decide) (by decide)]
    decide +kernel
  have h₆ := increasing.monotone (Nat.mul_le_mul_left 16 hs)
  exact h.cross_general hc (by omega) (by omega) (h₆.trans h₅) hz.2

end A211384Track20
#print axioms A211384Track20.TopBase.cross_small
