import A211384Track21TripleBoostFloor

/-!
# Long tripling lower bounds from verified divisor terms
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


set_option exponentiation.threshold 5000
set_option maxHeartbeats 200000000

theorem long_three {xs : List ℕ} (he : ¬Decrease N) (hn : 3*n≤N)
    (hl : 2*2^i*4331500≤n) (hm : 0< m ∧ m≤2^i*4331500)
    (hc : ∀ j ∈ xs, 0< j ∧ j≤5000000 ∧ j∣m)
    (hb : 0<readTerm 4331500 ∧ (2^B)^i*readTerm 4331500<jointRead xs) :
    2^B< mult 3 n := by
  have h₀ := high_three_chain he hn (by decide : 1<4331500) i hl
  by_contra! hh
  have h₁ := Nat.mul_le_mul_right (a 4331500) (h₀.trans (Nat.pow_le_pow_left hh i))
  rw [←mult_eq] at h₁
  rw [readTerm_eq (by decide) (by decide) hb.1.ne'] at hb
  exact hb.2.not_ge ((Nat.le_of_dvd (pos _ hm.1)
    (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2))).trans
      ((increasing.monotone hm.2).trans h₁))

theorem middle_three (he : ¬Decrease N) (hn : 3*n≤N)
    (hl : 69304000≤n) : 2^915< mult 3 n :=
  long_three (i:=3) (m:=34650000)
    (xs:=[4950000,3850000,3465000,3150000,2887500,1386000,2310000])
    he hn hl (by decide) (by decide) (by decide +kernel)

theorem final_three (he : ¬Decrease N) (hn : 3*n≤N)
    (hl : 138608000≤n) : 2^1040< mult 3 n :=
  long_three (i:=4) (m:=69300000)
    (xs:=[4950000,4620000,3150000,3850000,2772000,3300000,3465000,2887500,
      2100000,1980000,1260000,900000])
    he hn hl (by decide) (by decide) (by decide +kernel)

end A211384Track20
#print axioms A211384Track20.long_three
#print axioms A211384Track20.middle_three
#print axioms A211384Track20.final_three
