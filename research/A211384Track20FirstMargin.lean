import A211384Track20BlockPrime
import A211384Odd25Strength

/-!
# An exact accounting of the earlier row and the lost common multiples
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
def lossAt (p q z : ℕ) := rowProd p q z - mult (p*q) z

theorem First.loss_at (h : First p q z) :
    factorL p q z≤lossAt p q z ∧
    mult (p*q) z+lossAt p q z=rowProd p q z ∧
    factorL p q z∣lossAt p q z := by
  have hl := h.loss
  have hz := pos z (show 0<z by have := h.hz;omega)
  rw [mult_eq (p*q),←add_mul] at hl
  have h₀ : mult (p*q) z+factorL p q z≤rowProd p q z := Nat.le_of_mul_le_mul_right hl hz
  have h₁ : factorL p q z∣mult (p*q) z := by
    rw [factorL]
    apply Nat.lcm_dvd
    · apply (Nat.mul_dvd_mul_iff_right hz).mp
      rw [←mult_eq,←mult_eq,mul_comm p q,mul_assoc]
      exact term_dvd (dvd_mul_left ..)
    · apply (Nat.mul_dvd_mul_iff_right hz).mp
      rw [←mult_eq,←mult_eq,mul_assoc]
      exact term_dvd (dvd_mul_left ..)
  unfold lossAt
  exact ⟨by omega,by omega,Nat.dvd_sub (Nat.lcm_dvd_mul ..) h₁⟩

theorem First.margin (h : First p q z) (ht : 0<t) (hl : t<z) :
    a (p*t)*a (q*t)+(lossAt p q z*a z+block (p*q) z t)*a t ≤
      rowProd p q z*a z*a t := by
  have h₁ := h.super_before ht hl
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos h.hp.pos h.hq.pos))
  apply (Nat.add_le_add_right h₁ _).trans
  rw [←add_mul,←h.loss_at.2.1,add_mul (mult (p*q) z),←mult_eq (p*q)]
  have h₃ : a (p*q*t)+(lossAt p q z*a z+block (p*q) z t)=
      a (p*q*z)+lossAt p q z*a z := by unfold block;omega
  rw [h₃]

end A211384Track20
#print axioms A211384Track20.First.loss_at
#print axioms A211384Track20.First.margin
