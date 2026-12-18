import A211384Track20FirstAcross

/-!
# A jump to the right of every first decrease with an overlapping product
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
theorem First.right (h : First p q z) (hw : 1<x) (hi : 0< i) (hj : 0<y)
    (ho : ¬2∣i ∨ ¬2∣y) (hu : i*y*x<p*q*z)
    (ha : p*z≤ i*x) (hb : q*z≤y*x) :
    rowProd p q z*a z< mult (p*q) z*a x ∧
    factorG p q z*a z<(factorG p q z-1)*a x := by
  have hz : 0<z := by have := h.hz;omega
  have h₀ := super h.prior hi hj hw ho hu
  have h₁ := (Nat.mul_le_mul (increasing.monotone ha) (increasing.monotone hb)).trans h₀
  have h₂ := h₁.trans_lt (Nat.mul_lt_mul_of_pos_right (increasing hu) (pos _ (by omega)))
  have h₃ := Nat.mul_le_mul_right (a x) h.upper
  have h₄ := Nat.mul_lt_mul_of_pos_left h₂ (Nat.gcd_pos_of_pos_left (mult q z)
    (h.hp.pos.trans_le (mult_lower hz _)))
  change factorG p q z*(a (p*z)*a (q*z))<factorG p q z*(a (p*q*z)*a x) at h₄
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=a z)
    rw [rowProd,show mult p z*mult q z*a z*a z=mult p z*a z*(mult q z*a z) by ring,
      ←mult_eq,←mult_eq,mul_right_comm (mult (p*q) z),←mult_eq]
    exact h₂
  have ht := Nat.mul_lt_mul_of_pos_right h₄ (pos _ hz)
  have h₅ : factorG p q z*(a (p*z)*a (q*z))*a z<
      (factorG p q z-1)*(a (p*z)*a (q*z))*a x := by
    apply ht.trans_le
    rw [←mul_assoc (factorG ..),mul_right_comm (factorG .. * a (p*q*z)),
      mul_assoc (factorG ..) (a (p*q*z)) (a z)]
    exact h₃
  rw [mul_right_comm (factorG ..),mul_right_comm (factorG .. - 1)] at h₅
  exact Nat.lt_of_mul_lt_mul_right h₅

end A211384Track20
#print axioms A211384Track20.First.right
