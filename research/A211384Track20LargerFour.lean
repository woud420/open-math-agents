import A211384Track20LargerBase

/-!
# Fourfold growth for every row needed at the first odd pair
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
set_option exponentiation.threshold 4096
theorem high_four (he : ¬Decrease N) (hm : 714286≤ m) (hl : 4*m≤N) :
    2^637≤ mult 4 m := by
  have h₀ : 2^637*a m<a (4*m) := by
    by_cases hh : 1250000≤ m
    · exact high_tail he hh hl
    by_cases h : m≤1033000
    · have h₁ : 2^637*table5 1033000<readTerm 2857000 := by decide +kernel
      rw [table_eq _ (by decide) (by decide),readTerm_eq (by decide) (by decide)
        (by decide +kernel)] at h₁
      exact (Nat.mul_le_mul_left _ (increasing.monotone h)).trans_lt
        (h₁.trans_le (increasing.monotone (by omega)))
    have h₁ : 2^637*table5 1250000<readTerm 4132000 := by decide +kernel
    rw [table_eq _ (by decide) (by decide),readTerm_eq (by decide) (by decide)
      (by decide +kernel)] at h₁
    exact (Nat.mul_le_mul_left _ (increasing.monotone (by omega : m≤1250000))).trans_lt
      (h₁.trans_le (increasing.monotone (by omega)))
  rw [mult_eq] at h₀
  exact (Nat.lt_of_mul_lt_mul_right h₀).le

theorem eight_cap (hz : 2≤z) (hl : z≤142642) : a (8*z)≤2^637*a z :=
  upperRows_sound (xs:=[61961,116156,141359,142642]) (by decide +kernel) hz hl

theorem First.outer_floor (h : First p q z) (hq : p≤q) :
    714286≤q*z := by
  by_contra! hh
  have hl := h.product
  have hp' : 7≤p := by
    by_contra! hlo
    have := Nat.mul_le_mul_right (q*z) hlo.le
    rw [mul_assoc] at hl
    omega
  have hy := h.seven hp' hq
  have hz := h.hz
  have h₀ := Nat.mul_le_mul_right (q*z) hp'
  have h₁ := square_final hy (by omega : q*z≤714285)
  have h₂ := Nat.mul_le_mul_right (a (q*z))
    (increasing.monotone (Nat.mul_le_mul_right z hq))
  rw [←sq] at h₂
  have h₃ := (h₂.trans h₁).trans (increasing.monotone h₀)
  have h₄ := Nat.mul_le_mul_right (a (q*z))
    (Nat.le_mul_of_pos_right (mult p z) (pos _ (by omega : 0<z)))
  rw [←mult_eq p z] at h₄
  rw [mult_eq p (q*z)] at h₃
  exact h.hd.not_ge (Nat.le_of_mul_le_mul_right (h₄.trans h₃) (pos _ (by omega)))

end A211384Track20
#print axioms A211384Track20.high_four
#print axioms A211384Track20.eight_cap
#print axioms A211384Track20.First.outer_floor
