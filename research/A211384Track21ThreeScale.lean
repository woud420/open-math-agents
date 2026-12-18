import A211384Track21CrossGeneral
import A211384Track21Far

/-!
# A product bound at a semiprime preceding the first quotient decrease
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


theorem capped_sixteen (hp : p≤944) : a (16*p)≤2^122 := by
  apply (increasing.monotone (Nat.mul_le_mul_left 16 hp)).trans
  rw [←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem First.three_product (h : First p q z)
    (hs : p≤944) (hl : 2*p<q) :
    a (p*z)*a q ≤ a (q*z) := by
  have hp := h.hp.pos
  have hn := h.far (by omega)
  have hm := Nat.le_mul_of_pos_left (q*z) hp
  have h₁ := Nat.mul_le_mul_right (a (q*z/2))
    (high_binary h.prior (by omega : 120000≤q*z/2) (by
      rw [mul_assoc]
      have := Nat.mul_le_mul_right (q*z) h.hp.two_le
      omega))
  rw [←mult_eq] at h₁
  apply le_trans _ (h₁.trans (increasing.monotone (by omega : 2*(q*z/2)≤q*z)))
  by_cases hb : q≤16*p
  · have h₀ := (increasing.monotone hb).trans (capped_sixteen hs)
    have hx : p*z≤q*z/2 := by
      have := Nat.mul_le_mul_right z hl.le
      rw [mul_assoc] at this
      omega
    rw [mul_comm (a (p*z))]
    exact Nat.mul_le_mul h₀ (increasing.monotone hx)
  by_cases hz : z≤16
  · have h₀ := (increasing.monotone (show p*z≤16*p by
      rw [mul_comm];exact Nat.mul_le_mul_right p hz)).trans (capped_sixteen hs)
    have hx : q≤q*z/2 := by have := Nat.mul_le_mul_left q h.hz;omega
    exact Nat.mul_le_mul h₀ (increasing.monotone hx)
  have hu : 8*(2*p)≤p*z := by
    rw [show 8*(2*p)=p*16 by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hv : 8*(2*p)≤q := by omega
  -- Allow equality of the original product at the cutoff by doing the rounding here.
  obtain ⟨i,hi,hi',ha,hb'⟩ := odd_round (by omega : 0<8*p) (p*z)
  obtain ⟨j,hj,_,hc,hd⟩ := odd_round (by omega : 0<8*p) q
  have ho := Nat.mul_le_mul (show i*(8*p)≤2*(p*z) by omega)
    (show j*(8*p)≤2*q by omega)
  have hx : i*j*(8*p)≤q*z/2 := by
    have : 2*(i*j*(8*p))≤q*z := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<4*p by omega)
      convert ho using 1 <;> ring
    omega
  have hu' : i*j*(8*p)<p*q*z := by rw [mul_assoc p q];omega
  rw [mul_comm (2^122)]
  exact ((Nat.mul_le_mul (increasing.monotone ha) (increasing.monotone hc)).trans
    (A211384GrowthTriple.super h.prior hi hj (by omega : 1<8*p) (.inl hi') hu')).trans
    (Nat.mul_le_mul (increasing.monotone hx)
      ((increasing.monotone (by omega : 8*p≤16*p)).trans (capped_sixteen hs)))

end A211384Track20
#print axioms A211384Track20.capped_sixteen
#print axioms A211384Track20.First.three_product
