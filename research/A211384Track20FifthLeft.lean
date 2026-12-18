import A211384Track20FifthBounds

/-!
# The complementary fifth power when S divides U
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
variable {G h W Y F A b c f U S V X : ℕ}

theorem fifth_bound_left (hA : 4≤A) (hs : S=A^2*W) (hg : G=A^2*U)
    (hu : 56*W^2<U) (h₀ : 256*X*W<A^4*U) (hx : U≤X ∨ S^2≤X) :
    2^19*W^5<G^2 := by
  have h₁ := Nat.mul_le_mul_right (2^19 : ℕ) (Nat.zero_le (W^5))
  have hu' : 0<U := by omega
  have ha : 0<A := by omega
  rw [hg,mul_pow,←pow_mul]
  change 2^19*W^5<A^4*U^2
  rcases hx with h|h
  · have h₂ := Nat.mul_le_mul_right W h
    have h₃ : 256*W<A^4 := Nat.lt_of_mul_lt_mul_right (a:=U)
      (by linarith only [h₀,h₂])
    have h₄ := Nat.mul_lt_mul_of_pos_right h₃ (pow_pos hu' 2)
    have h₅ := Nat.pow_lt_pow_left hu (by decide : 2≠0)
    have h₆ := Nat.mul_le_mul_left W h₅.le
    linarith only [h₁,h₄,h₆]
  rw [hs] at h
  have h₂ := Nat.mul_le_mul_right W h
  have h₃ : 256*W^3<U := Nat.lt_of_mul_lt_mul_left (a:=A^4)
    (by linarith only [h₀,h₂])
  have h₄ := (Nat.mul_le_mul_right _ hu.le).trans_lt (Nat.mul_lt_mul_of_pos_left h₃ hu')
  have h₅ := Nat.mul_le_mul_right (U^2) (Nat.pow_le_pow_left hA 4)
  linarith only [h₁,h₄,h₅]

end A211384Track20
#print axioms A211384Track20.fifth_bound_left
