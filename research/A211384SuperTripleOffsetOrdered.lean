import A211384SuperTripleOffsetPowerGain

/-!
# Product estimates uniform down to inputs of two
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

theorem ordered (hv : 0<v) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℕ, 2≤y → y≤x → (v+1)*(x*y) ≤ v*n →
      y^k * (a x^2 * a y) < a n^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ratio_power hv k)
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (above_two (N^k*a N) ((v+1)*2) v hv (by omega))
  filter_upwards [eventually_gt_atTop (N^k*a N*a R)] with n hn x y hy hx h
  by_cases hu : N≤y
  · exact hN y hu x hx n h
  have hs : N^k*a N*a x < a n := by
    by_cases hw : R≤x
    · apply hR x hw n
      rw [mul_assoc, mul_comm 2]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy)).trans h
    exact (Nat.mul_le_mul_left _ (increasing.monotone (le_of_not_ge hw))).trans_lt
      (hn.trans_le (increasing.id_le n))
  have h₀ : x<n := by
    by_contra! hi
    have := Nat.mul_le_mul_left v hi
    exact (show v*x < (v+1)*(x*y) by
      exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega : 0<x)).trans_le
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega)))).not_ge (h.trans this)
  calc
    _ = y^k*a y*a x*a x := by ring
    _ ≤ N^k*a N*a x*a x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (increasing.monotone (by omega))))
    _ < _ := by
      rw [sq]
      exact Nat.mul_lt_mul_of_lt_of_lt hs (increasing h₀)

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.ordered
