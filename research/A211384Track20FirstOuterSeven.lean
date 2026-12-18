import A211384Track20FirstOuter

/-!
# When both primes are at least seven the first product exceeds five million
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
set_option maxHeartbeats 150000000 in
theorem square_final (hy : 180600≤y) (hu : y≤714285) :
    a y ^ 2 ≤ a (7*y) :=
  squareOuter_sound (xs:=[326039,545159,714285]) (by decide +kernel) hy hu

theorem First.outer_seven (h : First p q z) (hp : 7≤p) (hq : p≤q) :
    5000000<p*q*z := by
  by_contra! hl
  have hz := h.hz
  have hy := h.seven hp hq
  rw [mul_assoc] at hl
  have h₀ := Nat.mul_le_mul_right (q*z) hp
  have h₁ := square_final hy (by omega)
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
#print axioms A211384Track20.square_final
#print axioms A211384Track20.First.outer_seven
