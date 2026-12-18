import A211384Track21GcdTopSide

/-!
# Arbitrary loss at a small cofactor

The number k of moduli in the p-side term is at least two. In fact k is
at least the ratio of the two gcds.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem TopBase.small_loss_ratio (h : TopBase p q (r*x))
    (hr : r.Prime) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r)
    (hx : 1<x)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠p → s=r) :
    ∃ k, 2≤k ∧ mult p (r*x)=k*pitch p (r*x) ∧
      factorG p q (r*x)≤k*upperG p q (r*x) := by
  have hz : 3≤r*x := (by decide : 3≤2*2).trans (Nat.mul_le_mul hr.two_le hx)
  have hz₀ : 0<r*x := by omega
  obtain ⟨ha,hb,_⟩ := h.small_pitch hr hrq ho hx hs
  obtain ⟨k,hk⟩ := pitch_dvd h.hp.one_lt hz
  rw [mul_comm (pitch ..)] at hk
  have hv := h.hp.pos.trans_le (mult_lower (Nat.mul_pos h.hq.pos hz₀) p)
  have h₀ := h.toFirst.swap.transfer_upper
  rw [upperG,Nat.gcd_comm,←upperG,factorG,Nat.gcd_comm,←factorG,hk,
    ←mul_assoc,mul_comm _ k] at h₀
  have h₁ := h₀.symm.trans_le (Nat.mul_le_mul_left _ (ha.trans hb))
  have h₂ := Nat.le_of_mul_le_mul_right h₁ hv
  have h₃ := h.toFirst.strict_upperG
  refine ⟨k,?_,hk,h₂⟩
  by_contra! hh
  have := Nat.mul_le_mul_right (upperG p q (r*x)) (show k≤1 by omega)
  rw [one_mul] at this
  omega

end A211384Track20
#print axioms A211384Track20.TopBase.small_loss_ratio
