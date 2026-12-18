import A211384Track20LargerBase

/-!
# A lower bound for the greedy modulus at a binary crossing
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

theorem CrossLast.double_price (hc : CrossLast 2 q z 1 d) (hz : z≤x) (hd : 4*x≤d) :
    mult 2 z*a x<M d := by
  have hz' := hc.source.hz
  have h₁ := Nat.mul_le_mul_right (a x) (hc.bound x (by omega) (by omega))
  have h₂ := Nat.mul_le_mul_right (a (2*x)) (hc.bound (2*x) (by omega) (by omega))
  rw [←mult_eq] at h₁ h₂
  have h₃ := (Nat.mul_le_mul_left _ h₁).trans (h₂.trans
    (increasing.monotone (show 2*(2*x)≤d by omega)))
  have h₄ := hc.cost.trans (Nat.mul_le_mul_left _ (greedy d hc.size))
  exact Nat.lt_of_mul_lt_mul_left (h₃.trans_lt (by omega : a d< mult 2 z*M d))

theorem TopBase.cross_price (h : TopBase 2 q z) (hc : CrossLast 2 q z 1 d)
    (hd : 4*z≤d) (hx : 4*x≤d) :
    2^36*a x<M d := by
  have hz := h.binary_floor
  have hq := h.hq.two_le
  have hh := Nat.mul_le_mul_right z hq
  have hs := A211384GrowthTriple.high_double h.prior (show 12000≤z by omega)
    (by rw [mul_assoc];omega)
  exact (Nat.mul_le_mul hs (increasing.monotone (le_max_right z x))).trans_lt
    (hc.double_price (le_max_left z x) (by omega))

theorem quarter_product (he : ¬Decrease N) (hu : 32≤u) (hv : 32≤v) (hn : u*v≤N) :
    a u*a v ≤ a 16*a (u*v/4) := by
  obtain ⟨i,hi,hi',ha,hb⟩ := odd_round (by decide : 0<16) u
  obtain ⟨j,hj,_,hc,hd⟩ := odd_round (by decide : 0<16) v
  have ho := Nat.mul_le_mul (show i*16≤2*u by omega) (show j*16≤2*v by omega)
  have hl : 4*(i*j*16)≤u*v := by
    rw [show i*16*(j*16)=256*(i*j) by ring, show 2*u*(2*v)=4*(u*v) by ring] at ho
    omega
  have hm := Nat.mul_pos (Nat.mul_pos hi hj) (by decide : 0<16)
  have h₁ := (Nat.mul_le_mul (increasing.monotone ha) (increasing.monotone hc)).trans
    (A211384GrowthTriple.super he hi hj (by decide : 1<16) (.inl hi') (by omega))
  rw [mul_comm (a 16)]
  exact h₁.trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega)))

end A211384Track20
#print axioms A211384Track20.CrossLast.double_price
#print axioms A211384Track20.TopBase.cross_price
#print axioms A211384Track20.quarter_product
