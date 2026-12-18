import A211384Track20FifthLeft

/-!
# The complementary fifth power when U divides S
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

theorem fifth_bound_right (hw : 2≤W) (ha : 56*W<A^2) (hu : 28*W<U)
    (hs : S=A^2*W) (hg : G=A^2*U) (hv : S=U*V)
    (h₀ : 224*X*W^2<G) (hx : A≤X ∨ U≤X ∨ V≤X) :
    2^19*W^5<G^2 := by
  have h₁ := Nat.zero_le (W^5)
  have h₂ := Nat.pow_lt_pow_left h₀ (by decide : 2≠0)
  rcases hx with h|h|h
  · have h₃ := Nat.mul_le_mul_right (W^4) (Nat.pow_le_pow_left h 2)
    have h₄ := Nat.mul_le_mul_right (W^4) ha.le
    linarith only [h₁,h₂,h₃,h₄]
  · have h₃ := Nat.mul_le_mul_right (W^4) (Nat.pow_le_pow_left (hu.le.trans h) 2)
    have h₄ := Nat.mul_le_mul_right (W^5) hw
    linarith only [h₁,h₂,h₃,h₄]
  have hg' : 0<G := by omega
  have h₃ := Nat.mul_lt_mul_of_pos_right h₀ hg'
  have h₄ := Nat.mul_le_mul_right (W^2*G) h
  have h₅ := Nat.mul_le_mul_right (W^3) (Nat.pow_le_pow_left ha.le 2)
  have h₆ : V*(W^2*G) = (A^2)^2*W^3 := by
    rw [hg,show V*(W^2*(A^2*U))=A^2*W^2*(U*V) by ring,←hv,hs]
    ring
  linarith only [h₁,h₃,h₄,h₅,h₆]

end A211384Track20
#print axioms A211384Track20.fifth_bound_right
