import A211384Track20FirstStep

/-!
# Forcing an adjacent increase on the other side of the first decrease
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
def lost (p q z : ℕ) := mult p z-mult p (q*z)

theorem First.lost_eq (h : First p q z) :
    lossAt p q z=lost p q z*mult q z := by
  have h₁ : mult (p*q) z=mult p (q*z)*mult q z := by
    apply Nat.eq_of_mul_eq_mul_right (pos z (by have := h.hz;omega))
    rw [←mult_eq,mul_assoc (mult p (q*z)),←mult_eq,←mult_eq,mul_assoc]
  rw [lossAt,rowProd,h₁,lost,Nat.sub_mul]

theorem First.other (h : First p q z) (ht : 0<t) (hl : t<z)
    (hs : mult q z*block p z t<lossAt p q z*a z+block (p*q) z t) :
    mult q t< mult q z := by
  have h₀ := h.super_before ht hl
  rw [mult_eq q t,←mul_assoc] at h₀
  have h₁ := Nat.le_of_mul_le_mul_right h₀ (pos _ ht)
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left hl h.hp.pos)
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos h.hp.pos h.hq.pos))
  have h₆ : a (p*q*z)+lossAt p q z*a z=mult q z*a (p*z) := by
    rw [mult_eq (p*q),←add_mul,h.loss_at.2.1,rowProd,mul_comm (mult p z),mul_assoc,←mult_eq]
  rw [block,block,Nat.mul_sub] at hs
  by_contra! hh
  have h₇ := (Nat.mul_le_mul_left (a (p*t)) hh).trans h₁
  rw [mul_comm (a (p*t))] at h₇
  have := Nat.mul_le_mul_left (mult q z) h₂.le
  omega

theorem First.other_small (h : First p q z) (ht : 0<t) (hl : t<z)
    (hs : block p z t≤lost p q z*a z) : mult q t< mult q z := by
  apply h.other ht hl
  have h₁ := Nat.mul_le_mul_right (mult q z) hs
  rw [mul_right_comm,←h.lost_eq] at h₁
  rw [mul_comm (mult q z)]
  exact h₁.trans_lt (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt
    (increasing (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos h.hp.pos h.hq.pos)))))

end A211384Track20
#print axioms A211384Track20.First.lost_eq
#print axioms A211384Track20.First.other
#print axioms A211384Track20.First.other_small
