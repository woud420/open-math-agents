import A211384Track21GcdWindowExact
import A211384Track21Ratio

/-!
# The full ratio at the base and either side

In a first decrease with lower and upper gcd G>H, no rise on the two
rows requires (G−H)·a(z)<G·M(z). The same estimate at pz only needs
the opposite row and costs the increment inside [p(z−1),pz).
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

theorem First.base_loss (h : First p q z) (hz : 3≤z)
    (hp : mult p z≤ mult p (z-1)) (hq : mult q z≤ mult q (z-1)) :
    (factorG p q z-upperG p q z)*a z < factorG p q z*M z := by
  have h₀ := h.full_ratio (by omega : 1<z-1) (by omega) (Nat.mul_le_mul hp hq)
  have h₁ := Nat.mul_le_mul_left (factorG p q z) (greedy z hz)
  have h₂ := Nat.mul_le_mul_right (a z) h.strict_upperG.le
  rw [Nat.mul_sub] at h₁
  rw [Nat.sub_mul]
  omega

theorem First.base_loss_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hr : factorG p q z*M z≤(factorG p q z-upperG p q z)*a z)
    (hp : narrow p z) (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  by_cases ht : mult p (z-1)< mult p z
  · exact h.from_one_interior hz hc ht hp
  rw [mul_comm p q]
  exact h.swap.from_one_interior hz hc (lt_of_not_ge fun hh =>
    hr.not_gt (h.base_loss (by omega) (le_of_not_gt ht) hh)) hq

theorem First.side_loss (h : First p q z) (hz : 3≤z)
    (hq : mult q z≤ mult q (z-1)) :
    factorG p q z*a (p*(z-1)) < upperG p q z*a (p*z) := by
  have ht : a (p*(z-1)) < mult p (q*z)*a z := by
    by_contra! hh
    apply hq.not_gt (h.other_small (by omega : 0<z-1) (by omega) ?_)
    rw [block,lost,Nat.sub_mul,←mult_eq]
    omega
  have hv := h.swap.transfer_upper
  rw [upperG,Nat.gcd_comm,←upperG,factorG,Nat.gcd_comm,←factorG] at hv
  have h₀ := Nat.mul_lt_mul_of_pos_left ht
    (pair_gcd_pos h.hp.pos h.hq.pos (by omega : 0<z))
  rwa [←mul_assoc,←hv,mul_assoc,←mult_eq] at h₀

end A211384Track20
#print axioms A211384Track20.First.base_loss
#print axioms A211384Track20.First.base_loss_descent
#print axioms A211384Track20.First.side_loss
