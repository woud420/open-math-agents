import A211384Track20FirstRecord

/-!
# A lower bound from dilation of one side of a later overlap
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
theorem First.dilate (h : First p q z) (hx : 1<x) (hi : 0< i) (hy : 0<y)
    (ho : ¬2∣i ∨ ¬2∣y) (hu : i*y*x<p*q*z)
    (ha : p*z≤ i*t) (hb : q*z≤y*x) (he : x=k*t) :
    mult k (i*t)*a z<a x ∧
    factorG p q z*(mult k (i*t)*a z)<(factorG p q z-1)*a x := by
  have h₀ := super h.prior hi hy hx ho hu
  have h₁ := Nat.mul_le_mul_left (mult k (i*t)) (increasing.monotone ha)
  rw [←mult_eq,mul_left_comm k i,←he] at h₁
  have h₂ := (Nat.mul_le_mul h₁ (increasing.monotone hb)).trans h₀
  have h₃ := h₂.trans_lt (Nat.mul_lt_mul_of_pos_right (increasing hu) (pos _ (by omega)))
  have h₄ := Nat.mul_le_mul_right (a x) h.upper
  have hh : 0<factorG p q z := Nat.gcd_pos_of_pos_left _
    (h.hp.pos.trans_le (mult_lower (by have := h.hz;omega : 0<z) p))
  have hz : 0<z := by have := h.hz;omega
  have h₅ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h₃ hh) (pos _ hz)
  have h₆ : factorG p q z*(mult k (i*t)*a z)*(a (p*z)*a (q*z))<
      (factorG p q z-1)*a x*(a (p*z)*a (q*z)) := by
    rw [mul_right_comm (factorG .. - 1)]
    apply lt_of_lt_of_le _ h₄
    convert h₅ using 1 <;> first | rfl | ring
  have h₇ := Nat.lt_of_mul_lt_mul_right h₆
  exact ⟨Nat.lt_of_mul_lt_mul_left (h₇.trans_le
    (Nat.mul_le_mul_right _ (Nat.sub_le ..))),h₇⟩

end A211384Track20
#print axioms A211384Track20.First.dilate
