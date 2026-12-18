import A211384Track20FirstCrossBound
import A211384MidLargeRow

/-!
# Iterated tripling before the first binary crossing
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

theorem CrossLast.triple_chain (hc : CrossLast 2 q z 1 d)
    (hd : 2*(d/2)=d) (hx : 1<x) (i : ℕ) (hl : 2*3^i*x≤d) :
    mult (3^i) x≤ mult 4 (d/2)^i := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero]
    exact Nat.le_of_mul_le_mul_right (by rw [←mult_eq,one_mul,one_mul]) (pos _ (show 0<x by omega))
  | succ i ih =>
    rw [pow_succ',←mul_assoc,show 2*3=6 by decide,mul_assoc] at hl
    have h₀ := ih (by rw [mul_assoc];omega)
    have h₁ := hc.triple (hx.trans_le (Nat.le_mul_of_pos_left x (by positivity : 0<3^i))) hl hd
    have h₂ := Nat.mul_le_mul h₁.le h₀
    rw [pow_succ',pow_succ']
    apply Nat.le_of_mul_le_mul_right _ (pos _ (show 0<x by omega))
    apply le_trans _ (Nat.mul_le_mul_right (a x) h₂)
    rw [mul_assoc _ (mult _ _),←mult_eq (3^i),←mult_eq 3,←mult_eq (3*3^i),mul_assoc]

set_option exponentiation.threshold 25000 in
theorem CrossLast.big_triple (hc : CrossLast 2 q z 1 d)
    (hd : 2*(d/2)=d) (hl : 7130494800≤d) :
    2^3568< mult 4 (d/2) := by
  have h₀ := hc.triple_chain hd (by decide : 1<4890600) 6 (by omega)
  have h₁ := increasing (show 357*4890600<3^6*4890600 by decide)
  rw [mult_eq 357 4890600,mult_eq (3^6) 4890600] at h₁
  have h₂ := (A211384Short.Mid.large_357.trans (Nat.lt_of_mul_lt_mul_right h₁)).trans_le h₀
  by_contra! h
  exact h₂.not_ge ((Nat.pow_le_pow_left h 6).trans (by decide +kernel))

end A211384Track20
#print axioms A211384Track20.CrossLast.triple_chain
#print axioms A211384Track20.CrossLast.big_triple
