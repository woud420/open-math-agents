import A211384Dual18Free

/-!
# Unconditional exclusion of nine times a prime as the first low index
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem first_nine_impossible (hl : FirstLow (9*q)) (hq : q.Prime) : False := by
  have hd := hl.large
  have h₀ := first_sixth hl (m:=3*q) (by omega) (by omega)
  have h₁ : TwoBases 3 q 3 := A211384Universal.Budget.raised Nat.prime_three hq 1
  have h₂ := (by decide : 4∣a 3).trans (term_dvd (dvd_mul_right 3 q))
  have h₃ : M (9*q) ∣ 5*a (3*q) := by
    rw [show 9*q=3*q*3 by omega,h₁.exact_lcm,show q*3=3*q by omega]
    exact Nat.lcm_dvd (by rw [show a (3*3)=20 by decide +kernel];exact Nat.mul_dvd_mul_left 5 h₂)
      (dvd_mul_left ..)
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (by decide) (pos (3*q) (by omega))) h₃
  have h₅ := (three_jump hl.1 hl.2.1 hl.prev).2.2
  rw [show 6*(3*q)=2*(9*q) by omega] at h₀
  omega

end A211384Dual18
#print axioms A211384Dual18.first_nine_impossible
