import A211384Track20FirstOverlap

/-!
# The multiplier of the next term is smaller than the common divisor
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
theorem First.next_gap (h : First p q z) (hp : 4*(z+1)≤p) (hq : 3*(z+1)≤q) :
    a (z+1)<factorG p q z*(a (z+1)-a z) ∧
    a (z+1)/M (z+1)<factorG p q z := by
  have h₁ := h.adjacent hp hq
  have h₂ : 0<factorG p q z := Nat.gcd_pos_of_pos_left _
    (h.hp.pos.trans_le (mult_lower (by have := h.hz;omega : 0<z) p))
  rw [Nat.sub_mul,one_mul] at h₁
  have h₃ : a (z+1)<factorG p q z*(a (z+1)-a z) := by
    rw [Nat.mul_sub]
    omega
  have hz : 3≤z+1 := by have := h.hz;omega
  have h₄ := greedy _ hz
  rw [Nat.add_sub_cancel] at h₄
  refine ⟨h₃,(Nat.div_lt_iff_lt_mul (modulus_pos hz)).mpr ?_⟩
  exact h₃.trans_le (Nat.mul_le_mul_left _ h₄)

theorem First.next_composite (h : First p q z) (hp : 4*(z+1)≤p) (hq : 3*(z+1)≤q)
    (hg : factorG p q z≤a (z+1)) : ¬(z+1).Prime ∧ 2≤a (z+1)-a z := by
  have h₁ := (h.next_gap hp hq).1
  have h₂ : 2≤a (z+1)-a z := by
    by_contra! hh
    have h₃ := Nat.mul_le_mul_left (factorG p q z) (show a (z+1)-a z≤1 by omega)
    rw [mul_one] at h₃
    omega
  refine ⟨fun hi => ?_,h₂⟩
  have hz := h.hz
  have h₃ := OMA.A211384.prime_increment _ (by omega) hi
  rw [Nat.add_sub_cancel] at h₃
  omega

end A211384Track20
#print axioms A211384Track20.First.next_gap
#print axioms A211384Track20.First.next_composite
