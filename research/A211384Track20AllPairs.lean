import A211384Track20ParityProduct

/-!
# A single comparison for every pair of indices, avoiding any condition on their factorization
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
variable {g L : ℕ}

theorem both_gain (hx : 27≤x) (hy : 27≤y)
    (he : ¬Decrease N) (hl : x*y≤N) :
    2*a (x-1)*a y<a (x*y) ∨ 2*a x*a (y-1)<a (x*y) := by
  by_cases h : 2∣x ∨ ¬2∣y
  · exact .inl (mixed_gain hx (by omega) he hl h (by omega))
  have h₁ := mixed_gain hy (by omega : 2≤x) he (by rwa [mul_comm y x] : y*x≤N)
    (by omega) (by omega)
  rw [mul_right_comm,mul_comm y] at h₁
  exact .inr h₁

theorem gap_compare (hx : 3≤x) : a x<2*a (x-1)*(a x-a (x-1)) := by
  have h := increasing (by omega : x-1<x)
  have h₁ : 2≤a (x-1) := (show 2≤x-1 by omega).trans (increasing.id_le _)
  have h₂ := Nat.mul_le_mul_right (a x-a (x-1)) h₁
  have h₃ := Nat.mul_le_mul_left (a (x-1)) (show 1≤a x-a (x-1) by omega)
  rw [mul_one] at h₃
  rw [mul_assoc]
  omega

theorem strict_pair (hx : 27≤x) (hy : 27≤y)
    (he : ¬Decrease N) (hl : x*y≤N) :
    a x*a y < (a x-a (x-1))*(a y-a (y-1))*a (x*y) := by
  have aux {x y : ℕ} (hx : 27≤x) (hy : 27≤y)
      (h : 2*a (x-1)*a y<a (x*y)) :
      a x*a y<(a x-a (x-1))*(a y-a (y-1))*a (x*y) := by
    have h₀ := increasing (by omega : y-1<y)
    have h₁ := increasing (by omega : x-1<x)
    calc
      _ < 2*a (x-1)*(a x-a (x-1))*a y :=
        Nat.mul_lt_mul_of_pos_right (gap_compare (by omega)) (pos _ (by omega))
      _ = (a x-a (x-1))*(2*a (x-1)*a y) := by ring
      _ ≤ (a x-a (x-1))*a (x*y) := Nat.mul_le_mul_left _ h.le
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  rcases both_gain hx hy he hl with h|h
  · exact aux hx hy h
  rw [mul_comm (a x),mul_comm (a x-a (x-1)),mul_comm x y]
  rw [mul_right_comm,mul_comm x y] at h
  exact aux hy hx h

theorem every_pair (hx : 27≤x) (hy : 27≤y) (hl : x*y≤n)
    (hs : (a x-a (x-1))*(a y-a (y-1))*a n≤a x*a y) : Decrease (x*y) := by
  by_contra he
  exact (strict_pair hx hy he le_rfl).not_ge
    ((Nat.mul_le_mul_left _ (increasing.monotone hl)).trans hs)

end A211384Track20
#print axioms A211384Track20.both_gain
#print axioms A211384Track20.gap_compare
#print axioms A211384Track20.strict_pair
#print axioms A211384Track20.every_pair
