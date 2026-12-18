import A211384Track20Row

/-!
# Simultaneous quotient comparisons force an unusually large base jump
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
theorem First.large (h : First p q z) (ht : 1<t) (hl : t<z)
    (hr : rowProd p q z ≤ rowProd p q t) :
    a z < factorG p q z*(a z-a t) := by
  have hw := h.budget ht hl
  have hw' := Nat.mul_le_mul_right (a t) hr
  have hb := Nat.mul_pos (show 0<z-t by omega) (pos _ (Nat.mul_pos h.hp.pos h.hq.pos))
  have hv : factorL p q z*a z < rowProd p q z*(a z-a t) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  unfold rowProd at hv
  rw [←Nat.gcd_mul_lcm (mult p z) (mult q z),mul_comm (Nat.gcd ..),mul_assoc] at hv
  exact Nat.lt_of_mul_lt_mul_left (a := factorL p q z) hv

theorem First.rise (h : First p q z) (ht : 1<t) (hl : t<z)
    (hw : factorG p q z*(a z-a t)≤a z) :
    rowProd p q t<rowProd p q z ∧
    (mult p t< mult p z ∨ mult q t< mult q z) := by
  have hv := lt_of_not_ge (fun hr => (h.large ht hl hr).not_ge hw)
  exact ⟨hv,by by_contra! hn; exact hv.not_ge (Nat.mul_le_mul hn.1 hn.2)⟩

theorem First.greedy_rise (h : First p q z) (hz : 3≤z)
    (hw : factorG p q z≤a z/M z) :
    rowProd p q (z-1)<rowProd p q z ∧
    (mult p (z-1)< mult p z ∨ mult q (z-1)< mult q z) := by
  exact h.rise (by omega) (by omega)
    ((Nat.mul_le_mul_left _ (greedy z hz)).trans
      ((Nat.le_div_iff_mul_le (modulus_pos hz)).mp hw))

end A211384Track20
#print axioms A211384Track20.First.large
#print axioms A211384Track20.First.rise
#print axioms A211384Track20.First.greedy_rise
