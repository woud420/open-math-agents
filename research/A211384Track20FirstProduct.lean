import A211384Track20FirstOuterSeven
import A211384Track20FirstExtended2
import A211384Track20FirstExtended3
import A211384Track20FirstExtended5

/-!
# No mixed or odd prime decrease through five million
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
theorem First.ordered_product (h : First p q z) (hp : p≤q) (hz : 8645≤z)
    (ho : p≠2 ∧ q≠2 → 10990≤z) : 5000000<p*q*z := by
  by_contra! hl
  have ht := h.hp.two_le
  by_cases hh : p=2
  · subst p
    have h₁ : 3≤q := by have := h.ho;omega
    rw [mul_assoc] at hl
    exact h.hd.not_ge (extended_row_2 hz (Nat.mul_le_mul_right z h₁) (by omega))
  have h₀ := ho (by omega)
  by_cases hh' : p=3
  · subst p
    rw [mul_assoc] at hl
    exact h.hd.not_ge (extended_row_3 h₀ (Nat.mul_le_mul_right z hp) (by omega))
  by_cases hh'' : p=5
  · subst p
    rw [mul_assoc] at hl
    exact h.hd.not_ge (extended_row_5 h₀ (Nat.mul_le_mul_right z hp) (by omega))
  have := h.hp.eq_two_or_odd
  exact (h.outer_seven (by omega) hp).not_ge hl

theorem First.product (h : First p q z) : 5000000<p*q*z := by
  obtain ⟨r,s,t,h',he,ht,_,ho⟩ := h.raise_base
  rw [←he]
  rcases le_total r s with hh|hh
  · exact h'.ordered_product hh ht ho
  rw [mul_comm r]
  exact h'.swap.ordered_product hh ht (fun ha => ho ha.symm)

theorem no_decrease : ¬Decrease 5000001 := by
  intro he
  obtain ⟨p,q,z,h,hl⟩ := first_iff.mp he
  exact h.product.not_ge (by omega)

theorem finite_product (hx : 0<x) (hy : 0<y) (hz : 1<z) (ho : ¬2∣x ∨ ¬2∣y)
    (hl : x*y*z≤5000000) : a (x*z)*a (y*z)≤a (x*y*z)*a z :=
  super no_decrease hx hy hz ho (by omega)

end A211384Track20
#print axioms A211384Track20.First.ordered_product
#print axioms A211384Track20.First.product
#print axioms A211384Track20.no_decrease
#print axioms A211384Track20.finite_product
