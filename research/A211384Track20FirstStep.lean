import A211384Track20FirstThreshold

/-!
# Integral jumps at the first increase in the pair of quotient rows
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
theorem step_charge (hz : 3≤z) (hi : mult k (z-1)< mult k z) :
    a (z-1)+mult k z*(a z-a (z-1))≤block k z (z-1) := by
  have h₀ := increasing (show z-1<z by omega)
  have h₁ := Nat.mul_le_mul_right (a (z-1)) hi
  rw [Nat.succ_mul] at h₁
  have h₂ := Nat.mul_le_mul_left (mult k z) h₀.le
  rw [block,mult_eq k z,mult_eq k (z-1),Nat.mul_sub]
  omega

theorem First.big_block (h : First p q z) (hz : 3≤z)
    (hs : factorG p q z*(a z-a (z-1))≤a z) :
    a (z-1)+mult p z*(a z-a (z-1))≤block p z (z-1) ∨
    a (z-1)+mult q z*(a z-a (z-1))≤block q z (z-1) :=
  (h.rise (by omega) (by omega) hs).2.imp (step_charge hz) (step_charge hz)

theorem First.greedy_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hs : factorG p q z≤a z/M z)
    (hp : block p z (z-1)<a (z-1)+2*mult p z)
    (hq : block q z (z-1)<a (z-1)+2*mult q z) :
    Bad z ∧ Earlier (p*q*z) := by
  have h₁ : a z-a (z-1)<2 := by
    rcases (h.greedy_rise (by omega) hs).2 with h₀|h₀
    · have hv := (step_charge (by omega) h₀).trans_lt hp
      rw [mul_comm 2] at hv
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hv)
    have hv := (step_charge (by omega) h₀).trans_lt hq
    rw [mul_comm 2] at hv
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hv)
  have h₂ := increasing (show z-1<z by omega)
  have hb : Bad z := ⟨by omega,hc,by omega,by omega,by omega⟩
  have h₃ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₃ (show 0<z by omega),hb⟩

end A211384Track20
#print axioms A211384Track20.step_charge
#print axioms A211384Track20.First.big_block
#print axioms A211384Track20.First.greedy_descent
