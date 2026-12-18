import A211384Track21GcdTop

/-!
# Intervals bracketing every smaller prime divisor at a maximal base

Let z=r x with r<q. Maximality places Q_p(q x) below the
final quotient. Every earlier admissible multiple j z has Q_p(j z)
at least the initial quotient. Comparing at either ordering
of q x and j z recovers the full loss without an alignment hypothesis.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem TopBase.bracket_cofactor (h : TopBase p q (r*x))
    (hr : r.Prime) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r)
    (hx : 1<x) (hj : 0<y) (hj' : y<q) (hy : ¬2∣p ∨ ¬2∣y) :
    (y*r<q → factorG p q (r*x)*a (y*(r*x)) < upperG p q (r*x)*a (q*x)) ∧
    (q<y*r → factorG p q (r*x)*a (p*(q*x)) < upperG p q (r*x)*a (p*(y*(r*x)))) := by
  have hx₀ : 0<x := by omega
  have hz₀ := Nat.mul_pos hr.pos hx₀
  have h₀ := (h.small_cofactor hr hrq ho hx).2
  have h₁ := mono_product h.prior h.hp.pos h.hz hj hy
    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hj' h.hp.pos) hz₀)
  have h₂ := h.toFirst.swap.transfer_upper
  rw [upperG,Nat.gcd_comm,←upperG,factorG,Nat.gcd_comm,←factorG] at h₂
  have h₃ := ((Nat.mul_le_mul_left _ h₀).trans_eq h₂.symm).trans
    (Nat.mul_le_mul_left _ h₁)
  have hu := upperG_pos h.hp.pos h.hq.pos hz₀
  constructor
  · intro hl
    have hi := increasing (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right hl hx₀) h.hp.pos)
    rw [mul_assoc y r,mult_eq p (y*(r*x)),mult_eq p (q*x)] at hi
    have h₄ := Nat.mul_lt_mul_of_pos_left hi hu
    rw [←mul_assoc] at h₄
    have h₅ := (Nat.mul_le_mul_right _ h₃).trans_lt h₄
    rw [mul_assoc,mul_left_comm (factorG ..),mul_left_comm (upperG ..)] at h₅
    exact Nat.lt_of_mul_lt_mul_left h₅
  intro hl
  have hi := increasing (Nat.mul_lt_mul_of_pos_right hl hx₀)
  rw [mul_assoc y r] at hi
  have h₄ := (Nat.mul_le_mul_right _ h₃).trans_lt
    (Nat.mul_lt_mul_of_pos_left hi (Nat.mul_pos hu
      (h.hp.pos.trans_le (mult_lower (Nat.mul_pos hj hz₀) p))))
  rwa [mul_assoc,mul_assoc,←mult_eq,←mult_eq] at h₄

end A211384Track20
#print axioms A211384Track20.TopBase.bracket_cofactor
