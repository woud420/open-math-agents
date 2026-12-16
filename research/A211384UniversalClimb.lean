import A211384UniversalGrowth
import A211384GlobalTriple

/-!
# Growth at a product using disjoint intervals

Each expense of 10/3 in the multiplier earns a factor exceeding 292.
Starting with a triple instead of a single step earns a further factor of four.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
open A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {n y k t x : ℕ}

theorem climb (hy : 600≤y) (hu : n ≤ 2^128)
    (hc : 10^k*(y+1) ≤ 3^k*(n+1)) : 292^k*a y ≤ a n := by
  induction k generalizing n with
  | zero => simp only [pow_zero,one_mul,Nat.add_le_add_iff_right] at hc ⊢;exact increasing.monotone hc
  | succ k ih =>
    let r := (3*n+6)/10
    have hr : 3*(n+1)≤10*(r+1) := by unfold r;omega
    have h₀ : 10^k*(y+1) ≤ 3^k*(r+1) := by
      rw [pow_succ,pow_succ,mul_assoc,mul_assoc] at hc
      have hh := hc.trans (Nat.mul_le_mul_left _ hr)
      rw [mul_left_comm, mul_left_comm _ 10 (r+1)] at hh
      exact Nat.le_of_mul_le_mul_left hh (by decide)
    have h₁ : y+1 ≤ r+1 := Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3≤10) _)).trans h₀)
      (by positivity)
    have h₂ := ih (n:=r) (by unfold r;omega) h₀
    have h₃ := effective (hy.trans (Nat.le_of_succ_le_succ h₁)) (by unfold r;omega)
      (show 10*r≤3*n+6 by unfold r;omega)
    rw [pow_succ',mul_assoc]
    omega

end A211384Universal.Budget
#print axioms A211384Universal.Budget.climb
