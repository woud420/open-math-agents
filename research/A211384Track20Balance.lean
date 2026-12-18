import A211384Track20Rise

/-!
# The weighted cost of two earlier blocks at the first decrease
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
def block (k z t : ℕ) := a (k*z)-a (k*t)

theorem First.diagonal (h : First p q z) (ht : 1<t) (hl : t<z) :
    a (p*t)*a (q*t)<rowProd p q z*a z*a t := by
  have h₁ := Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos h.hp.pos h.hq.pos)
  have h₂ := super h.prior h.hp.pos h.hq.pos ht h.odd h₁
  exact h₂.trans_lt (Nat.mul_lt_mul_of_pos_right
    ((increasing h₁).trans h.cross) (pos t (by omega)))

theorem balance_aux (htz : t≤z) (hu : 0<u) (hv : 0<v) (ha : x+u=p*z) (hb : y+v=q*z)
    (hh : x*y<p*q*z*t) :
    p*q*(z-t) < u*q+v*p := by
  have hw : p*q*z*z+u*v=x*y+(u*q+v*p)*z := by
    calc
      _ = (p*z)*(q*z)+u*v := by ring
      _ = x*y+u*(q*z)+v*(p*z) := by rw [←ha,←hb];ring
      _ = _ := by ring
  have hd : p*q*z*z < p*q*z*t+(u*q+v*p)*z := by
    have := Nat.mul_pos hu hv
    omega
  rw [mul_right_comm (p*q) z t,←add_mul] at hd
  have hr := Nat.lt_of_mul_lt_mul_right hd
  have := Nat.mul_le_mul_left (p*q) htz
  rw [Nat.mul_sub_left_distrib]
  omega

theorem First.balance (h : First p q z) (ht : 1<t) (hl : t<z) :
    rowProd p q z*(a z-a t) < block p z t*mult q z+block q z t*mult p z := by
  have hp := increasing (Nat.mul_lt_mul_of_pos_left hl h.hp.pos)
  have hq := increasing (Nat.mul_lt_mul_of_pos_left hl h.hq.pos)
  exact balance_aux (increasing hl).le (Nat.sub_pos_of_lt hp) (Nat.sub_pos_of_lt hq)
    ((Nat.add_sub_of_le hp.le).trans (mult_eq ..))
    ((Nat.add_sub_of_le hq.le).trans (mult_eq ..)) (h.diagonal ht hl)

end A211384Track20
#print axioms A211384Track20.First.diagonal
#print axioms A211384Track20.balance_aux
#print axioms A211384Track20.First.balance
