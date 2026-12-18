import A211384Track20Balance

/-!
# A smaller counterexample from the combined increases at a first decrease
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
def charge (p q z : ℕ) :=
  block p z (z-1)*mult q z+block q z (z-1)*mult p z

theorem First.recover (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hs : charge p q z≤2*rowProd p q z) :
    Bad z ∧ Earlier (p*q*z) := by
  have hw := (h.balance (by omega : 1<z-1) (by omega)).trans_le hs
  rw [mul_comm 2] at hw
  have hj := Nat.lt_of_mul_lt_mul_left hw
  have hi := increasing (show z-1<z by omega)
  have hb : Bad z := ⟨by omega,hc,by omega,by omega,by omega⟩
  have hl : 1<p*q := by
    have := Nat.le_mul_of_pos_right p h.hq.pos
    exact h.hp.one_lt.trans_le this
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right hl (show 0<z by omega),hb⟩

theorem First.recover_both (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hp : block p z (z-1) ≤ mult p z) (hq : block q z (z-1) ≤ mult q z) :
    Bad z ∧ Earlier (p*q*z) := by
  apply h.recover hz hc
  rw [charge,rowProd,two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hp)
    ((Nat.mul_le_mul_right _ hq).trans_eq (mul_comm ..))

theorem First.scale_increase (h : First p q z) (hz : 26≤z)
    (hc : ¬z.Prime) (he : ¬Earlier (p*q*z)) :
    2*rowProd p q z<charge p q z :=
  lt_of_not_ge fun hs => he (h.recover hz hc hs).2

end A211384Track20
#print axioms A211384Track20.First.recover
#print axioms A211384Track20.First.recover_both
#print axioms A211384Track20.First.scale_increase
