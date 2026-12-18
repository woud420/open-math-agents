import A211384Track21GcdCore

/-!
# Exact criterion for a prime quotient decrease
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}

theorem product_three (hp : p.Prime) (hq : q.Prime) (hz : 0<z) : 3≤p*q*z :=
  ((show 3≤2*2 by decide).trans (Nat.mul_le_mul hp.two_le hq.two_le)).trans
    (Nat.le_mul_of_pos_right _ hz)

theorem pair_at_product (hp : p.Prime) (hq : q.Prime) (hz : 0<z) :
    a (p*q*z)=pairBase p q z*(pairCarry p q z*(a (p*q*z)/M (p*q*z))) := by
  rw [←mul_assoc,←pair_modulus hp hq hz,Nat.mul_div_cancel'
    (modulus_dvd (product_three hp hq hz))]

theorem pair_budget (p q z : ℕ) :
    mult p z * a (q*z)=pairBase p q z*factorG p q z := by
  rw [mult_eq q z,pairBase_eq,factorL,factorG,←mul_assoc,mul_right_comm
    (Nat.lcm ..),mul_comm (Nat.lcm ..),Nat.gcd_mul_lcm]

/-- All proper divisors of the base contribute to the same budget. -/
theorem decrease_iff_carry (hp : p.Prime) (hq : q.Prime) (hz : 0<z) :
    mult p (q*z) < mult p z ↔
      pairCarry p q z*(a (p*q*z)/M (p*q*z))<factorG p q z := by
  rw [←Nat.mul_lt_mul_right (pos _ (Nat.mul_pos hq.pos hz)),
    ←mult_eq p (q*z),←mul_assoc,pair_budget]
  nth_rw 1 [pair_at_product hp hq hz]
  rw [Nat.mul_lt_mul_left (pairBase_pos hp.pos hq.pos hz)]

theorem pairCarry_pos (hp : p.Prime) (hq : q.Prime) (hz : 0<z) : 0<pairCarry p q z := by
  have hv := modulus_pos (product_three hp hq hz)
  rw [pair_modulus hp hq hz] at hv
  exact Nat.pos_of_mul_pos_left hv

theorem First.joint (h : First p q z) :
    pairCarry p q z≤pairCarry p q z*(a (p*q*z)/M (p*q*z)) ∧
    pairCarry p q z*(a (p*q*z)/M (p*q*z))<factorG p q z := by
  have hz := h.hz
  have hz' : 0<z := by omega
  have ha := pos _ (Nat.mul_pos (Nat.mul_pos h.hp.pos h.hq.pos) hz')
  rw [pair_at_product h.hp h.hq hz'] at ha
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left ha)),(decrease_iff_carry h.hp h.hq hz').mp h.hd⟩

theorem First.carry_lt (h : First p q z) : pairCarry p q z<factorG p q z :=
  h.joint.1.trans_lt h.joint.2

theorem First.at_deletion (h : First p q z) (ht : t ∈ z.properDivisors) :
    a (p*q*t) ∣ pairBase p q z * pairCarry p q z :=
  (pairCarry_dvd h.hp.pos h.hq.pos).mp (dvd_refl _) t ht

end A211384Track20
#print axioms A211384Track20.decrease_iff_carry
#print axioms A211384Track20.First.joint
#print axioms A211384Track20.First.at_deletion
