import A211384Track20Loss

/-!
# The cost of every earlier row at the least decrease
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
def rowProd (p q z : ℕ) := mult p z*mult q z

theorem First.earlier (h : First p q z) (ht : 1<t) (hl : t<z) :
    rowProd p q t*a t ≤ a (p*q*t) := by
  have hm := mono_product h.prior h.hp.pos ht h.hq.pos h.odd
    (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos h.hp.pos h.hq.pos))
  rw [rowProd,mul_assoc,←mult_eq q,mul_assoc p q,mult_eq p (q*t)]
  exact Nat.mul_le_mul_right _ hm

theorem row_width (hu : 0<u) (hl : t≤z) :
    a (u*t)+(z-t)*a u ≤ a (u*z) := by
  have hm : mult t u+(z-t) ≤ mult z u := by
    have hi : StrictMono (fun i => mult i u) := by
      intro i j hij
      apply Nat.lt_of_mul_lt_mul_right (a := a u)
      change mult i u*a u< mult j u*a u
      rw [←mult_eq,←mult_eq]
      exact increasing (Nat.mul_lt_mul_of_pos_right hij hu)
    induction z,hl using Nat.le_induction with
    | base => simp
    | succ z hz ih =>
      have h : mult z u < mult (z+1) u := hi (by omega : z<z+1)
      omega
  rw [mul_comm u t,mul_comm u z,mult_eq t,mult_eq z,←add_mul]
  exact Nat.mul_le_mul_right _ hm

theorem First.budget (h : First p q z) (ht : 1<t) (hl : t<z) :
    rowProd p q t*a t+(z-t)*a (p*q)+factorL p q z*a z ≤ rowProd p q z*a z := by
  have hw := row_width (Nat.mul_pos h.hp.pos h.hq.pos) hl.le
  exact (Nat.add_le_add_right
    ((Nat.add_le_add_right (h.earlier ht hl) _).trans hw) _).trans h.loss

end A211384Track20
#print axioms A211384Track20.First.earlier
#print axioms A211384Track20.row_width
#print axioms A211384Track20.First.budget
