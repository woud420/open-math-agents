import A211384Track20First

/-!
# At least one common multiple is lost at a prime decrease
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
def factorG (p q z : ℕ) := Nat.gcd (mult p z) (mult q z)
def factorL (p q z : ℕ) := Nat.lcm (mult p z) (mult q z)

theorem First.loss (h : First p q z) :
    a (p*q*z)+factorL p q z*a z ≤ mult p z*mult q z*a z := by
  have hu : mult p z ∣ mult p (q*z)*mult q z := by
    have he : mult p (q*z)*mult q z=mult q (p*z)*mult p z := by
      apply Nat.eq_of_mul_eq_mul_right (pos z (by have := h.hz;omega))
      rw [mul_assoc,←mult_eq,←mult_eq,mul_assoc,←mult_eq,←mult_eq,mul_left_comm p q]
    rw [he]
    exact dvd_mul_left ..
  have hl : factorL p q z ∣ mult p (q*z)*mult q z :=
    Nat.lcm_dvd hu (dvd_mul_left ..)
  obtain ⟨k,hk⟩ := hl
  have hv := Nat.mul_lt_mul_of_pos_right h.hd
    (h.hq.pos.trans_le (mult_lower (by have := h.hz;omega : 0<z) q))
  rw [hk,←Nat.gcd_mul_lcm (mult p z) (mult q z),
    ←show factorG p q z = Nat.gcd (mult p z) (mult q z) from rfl,
    ←show factorL p q z = Nat.lcm (mult p z) (mult q z) from rfl,mul_comm (factorG ..)] at hv
  have hw := Nat.mul_le_mul_left (factorL p q z)
    (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hv))
  rw [Nat.mul_succ,←hk,mul_comm (factorL ..) (factorG ..),factorG,factorL,
    Nat.gcd_mul_lcm] at hw
  rw [mul_assoc p q,mult_eq p (q*z),mult_eq q z,←mul_assoc,←add_mul]
  exact Nat.mul_le_mul_right _ hw

theorem First.weighted (h : First p q z) :
    factorG p q z*a (p*q*z)+mult p z*mult q z*a z ≤
      factorG p q z*(mult p z*mult q z*a z) := by
  have hw := Nat.mul_le_mul_left (factorG p q z) h.loss
  rw [mul_add,←mul_assoc (factorG ..) (factorL ..),factorG,factorL,Nat.gcd_mul_lcm] at hw
  exact hw

end A211384Track20
#print axioms A211384Track20.First.loss
#print axioms A211384Track20.First.weighted
