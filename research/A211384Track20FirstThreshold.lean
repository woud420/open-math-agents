import A211384Track20FirstFull

/-!
# An increased recovery threshold independent of the final mixed block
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
theorem First.charge_floor (h : First p q z) (ht : 0<t) (hl : t<z) :
    rowProd p q z*(a z-a t)+lossAt p q z*a t < expense p q z t := by
  have h₁ := h.full ht hl
  have h₂ : 0<block (p*q) z t*a t :=
    Nat.mul_pos (Nat.sub_pos_of_lt (increasing
      (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos h.hp.pos h.hq.pos)))) (pos _ ht)
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [add_mul,mul_right_comm (lossAt ..)]
  unfold correction at h₁
  rw [add_mul] at h₁
  omega

theorem First.recover_loss (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hs : charge p q z≤2*rowProd p q z+lossAt p q z*a (z-1)) :
    Bad z ∧ Earlier (p*q*z) := by
  have hw := (h.charge_floor (by omega : 0<z-1) (by omega)).trans_le hs
  rw [mul_comm 2] at hw
  have hj := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hw)
  have hi := increasing (show z-1<z by omega)
  have hb : Bad z := ⟨by omega,hc,by omega,by omega,by omega⟩
  have hl : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right hl (show 0<z by omega),hb⟩

theorem First.expensive (h : First p q z) (hz : 3≤z) (b : ℕ)
    (hb : b*factorG p q z≤a (z-1)) :
    (b+1)*rowProd p q z<charge p q z := by
  have h₁ := h.charge_floor (by omega : 0<z-1) (by omega)
  have h₂ := increasing (show z-1<z by omega)
  have h₃ := Nat.mul_le_mul h.loss_at.1 hb
  have h₄ : factorL p q z*(b*factorG p q z)=b*rowProd p q z := by
    rw [mul_left_comm,mul_comm (factorL ..),factorG,factorL,Nat.gcd_mul_lcm,rowProd]
  rw [h₄] at h₃
  have h₅ := Nat.mul_le_mul_left (rowProd p q z) (show 1≤a z-a (z-1) by omega)
  rw [mul_one] at h₅
  rw [add_mul,one_mul,add_comm]
  exact (Nat.add_le_add h₅ h₃).trans_lt h₁

end A211384Track20
#print axioms A211384Track20.First.charge_floor
#print axioms A211384Track20.First.recover_loss
#print axioms A211384Track20.First.expensive
