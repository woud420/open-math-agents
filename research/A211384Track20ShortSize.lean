import A211384Track20ShortReduce

/-!
# Forcing a second power of the complementary factor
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
variable {G h W A c f U m S : ℕ}

theorem small_residue (hw : 2≤W) (ha : 64≤A) (hs : S=A^2*W) (hc : 4*c<A)
    (hf : 0<h*f) (hu : 4*(h*f)*W<U) (hg : G=A^2*U)
    (h₇ : 7≤h*f) (hl : G≤1024*W^2) :
    1+c^2*(h*f)<S ∧ 1+c^2*(h*f)<U := by
  have h₁ := Nat.mul_le_mul_right W h₇
  have h₂ : 28*W<U := by rw [mul_assoc 4] at hu;omega
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂ (pow_pos (by omega : 0<A) 2)
  have h₄ : A^2<40*W := by
    apply Nat.lt_of_mul_lt_mul_right (a:=W)
    linarith only [h₃,hg,hl,Nat.zero_le (W^2)]
  have h₅ : 16*c^2<A^2 := by
    have := Nat.pow_lt_pow_left hc (by decide : 2≠0)
    rwa [mul_pow] at this
  have h₆ := Nat.mul_lt_mul_of_pos_right h₅ hf
  have h₈ := Nat.mul_lt_mul_of_pos_right h₄ hf
  have h₉ := Nat.mul_lt_mul_of_pos_left hu (pow_pos (by omega : 0<A) 2)
  have h₁₀ := Nat.mul_lt_mul_of_pos_right h₆ (by omega : 0<W)
  have h₁₁ : 1024*W≤A^2*W := Nat.mul_le_mul_right W
    ((by decide : 1024≤64^2).trans (Nat.pow_le_pow_left ha 2))
  have h₁₂ : 64≤U := by
    have h₁₃ := Nat.pow_le_pow_left ha 2
    omega
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=W)
    rw [hs]
    have h₁₃ := Nat.mul_le_mul_right W h₁₁
    linarith only [h₉,h₁₀,hg,hl,h₁₃,show W≤W^2 by nlinarith,hw]
  linarith only [h₆,h₈,hu,h₁₂]

end A211384Track20
#print axioms A211384Track20.small_residue
