import A211384Track21GcdRow

/-!
# Three simultaneous common factors at a least prime decrease
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}

/-- The part of the term above both single deletions. -/
def upperG (p q t : ℕ) := Nat.gcd (mult p (q*t)) (mult q (p*t))

/-- Common factors requiring one removal from the base. -/
def sideG (p q r t : ℕ) := (factorG r q (p*t)).lcm (factorG r p (q*t))

theorem upperG_eq (hp : 0<p) (hq : 0<q) (ht : 0<t) :
    upperG p q t * pairBase p q t = a (p*q*t) := by
  have h : (mult p (q*t)).gcd (mult q (p*t))* (a (q*t)).lcm (a (p*t)) = a (p*q*t) := by
    rw [mul_comm]
    exact A211384Short.Triple.complement (pos _ (Nat.mul_pos (Nat.mul_pos hp hq) ht))
      (by rw [mul_comm,←mult_eq,mul_assoc]) (by rw [mul_comm,←mult_eq,mul_comm p q,mul_assoc])
  rw [upperG,pairBase,Nat.lcm_comm]
  exact h

theorem upperG_pos (hp : 0<p) (hq : 0<q) (ht : 0<t) : 0<upperG p q t := by
  have h := pos _ (Nat.mul_pos (Nat.mul_pos hp hq) ht)
  rw [←upperG_eq hp hq ht] at h
  exact Nat.pos_of_mul_pos_right h

theorem First.strict_upperG (h : First p q z) : upperG p q z < factorG p q z := by
  have hz : 0<z := by have := h.hz;omega
  apply Nat.lt_of_mul_lt_mul_right (a:=pairBase p q z)
  rw [upperG_eq h.hp.pos h.hq.pos hz,mul_comm (factorG ..),←pair_budget,mul_assoc]
  rw [mult_eq p (q*z)]
  exact Nat.mul_lt_mul_of_pos_right h.hd (pos _ (Nat.mul_pos h.hq.pos hz))

theorem First.prior_upperG (h : First p q z) (ht : 0<t) (hl : t<z) :
    factorG p q t ≤ upperG p q t := by
  have h₀ := h.super_before ht hl
  rw [←pairBase_product,←upperG_eq h.hp.pos h.hq.pos ht,
    mul_right_comm (factorG ..)] at h₀
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right h₀ (pos _ ht))
    (pairBase_pos h.hp.pos h.hq.pos ht)

theorem sideG_pos (hp : 0<p) (hq : 0<q) (hr : 0<r) (ht : 0<t) :
    0<sideG p q r t :=
  Nat.lcm_pos (pair_gcd_pos hr hq (Nat.mul_pos hp ht))
    (pair_gcd_pos hr hp (Nat.mul_pos hq ht))

theorem sideG_dvd (hp : 0<p) (hq : 0<q) (hr : 0<r) (ht : 0<t) :
    (a (p*q*t)).gcd (pairBase p q (r*t)) ∣ sideG p q r t * pairBase p q t := by
  rw [gcd_pairBase hp hq hr ht,sideG,pairBase]
  exact Nat.lcm_dvd (Nat.mul_dvd_mul (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_left ..))
    (Nat.mul_dvd_mul (Nat.dvd_lcm_right ..) (Nat.dvd_lcm_right ..))

end A211384Track20
#print axioms A211384Track20.upperG_eq
#print axioms A211384Track20.First.strict_upperG
#print axioms A211384Track20.First.prior_upperG
#print axioms A211384Track20.sideG_dvd
