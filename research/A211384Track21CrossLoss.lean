import A211384Track21CrossTwin

/-!
# Integral bounds on the lost quotient at a crossing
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

theorem CrossLast.weighted_cost (hc : CrossLast p q z 1 d) :
    (mult p z-mult p d)*a d< mult p z*M d := by
  have h₀ := Nat.mul_le_mul_right (a (d-1)) hc.before
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_left
    (show d-1<d by have := hc.size;omega) hc.source.hp.pos)
  rw [←mult_eq] at h₀
  rw [mult_eq p d] at h₁
  have h₂ := Nat.mul_le_mul_left (mult p z) (greedy _ hc.size)
  rw [Nat.mul_sub] at h₂
  have h₃ := Nat.mul_lt_mul_of_pos_right hc.low (pos d (by have := hc.size;omega))
  rw [Nat.sub_mul]
  omega

theorem CrossLast.power_loss (hc : CrossLast 2 q z 1 d)
    (hr : r.Prime) (he : d=2^(i+1)*r) (hl : 2*z≤d) :
    (mult 2 z-mult 2 d)*factorG 2 r (2^i)< mult 2 (2^i) := by
  have hz := hc.source.hz
  have hv : 2*(d/2)=d := by rw [pow_succ',mul_assoc] at he;omega
  have h₁ := Nat.mul_le_mul_right (a (d/2)) (hc.bound (d/2) (by omega) (by omega))
  rw [←mult_eq,hv] at h₁
  have h₂ := (Nat.mul_le_mul_left _ h₁).trans_lt hc.weighted_cost
  rw [mul_left_comm] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_left h₂
  have h₄ : 0<factorG 2 r (2^i) := Nat.gcd_pos_of_pos_left _
    (Nat.zero_lt_two.trans_le (mult_lower (by positivity) 2))
  have h₅ := Nat.mul_lt_mul_of_pos_left h₃ h₄
  rw [(hc.ratio hr he).1,←mul_assoc,mul_comm (factorG ..)] at h₅
  exact Nat.lt_of_mul_lt_mul_right h₅

theorem CrossLast.twice_loss (hc : CrossLast 2 q z 1 (2*r)) (hr : r.Prime) (hl : z≤r) :
    mult 2 z≤ mult 2 (2*r)+2 := by
  have h₀ := hc.power_loss hr (i:=0) (by simp) (by omega)
  rw [pow_zero,show mult 2 1=3 by decide] at h₀
  have h₁ : 0<factorG 2 r 1 := Nat.gcd_pos_of_pos_left _ (by decide : 0< mult 2 1)
  have := Nat.le_mul_of_pos_right (mult 2 z-mult 2 (2*r)) h₁
  omega

theorem CrossLast.four_loss (hc : CrossLast 2 q z 1 (4*r)) (hr : r.Prime) (hl : z≤2*r) :
    mult 2 z=mult 2 (4*r)+1 ∧ factorG 2 r 2=1 := by
  have h₀ := hc.power_loss hr (i:=1) (by norm_num) (by omega)
  rw [pow_one,show mult 2 2=2 by decide] at h₀
  have h₁ : 0<factorG 2 r 2 := Nat.gcd_pos_of_pos_left _ (by decide : 0< mult 2 2)
  have h₂ := Nat.le_mul_of_pos_right (mult 2 z-mult 2 (4*r)) h₁
  have h₃ := hc.low
  have := Nat.le_mul_of_pos_left (factorG 2 r 2) (Nat.sub_pos_of_lt h₃)
  omega

end A211384Track20
#print axioms A211384Track20.CrossLast.weighted_cost
#print axioms A211384Track20.CrossLast.power_loss
#print axioms A211384Track20.CrossLast.twice_loss
#print axioms A211384Track20.CrossLast.four_loss
