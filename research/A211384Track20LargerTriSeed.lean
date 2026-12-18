import A211384Track20LargerArity

/-!
# Finite inequalities for tripling with a higher base threshold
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
set_option maxHeartbeats 200000000 in
theorem tri_seed_strong (hl : 150000≤n) (hu : n≤1664100) :
    2^220≤ mult 3 n := by
  have h : 2^220*a n<a (3*n) := triCover_sound
    (xs:=[178199,232049,330989,550619,1130499,1664100])
    (by decide +kernel) hl hu
  rw [mult_eq] at h
  exact (Nat.lt_of_mul_lt_mul_right h).le

theorem high_cap_three (hl : 2≤n) (hu : n≤120889) : mult 3 n≤2^220 := by
  have h : a (3*n)≤2^220*a n := upperRows_sound
    (xs:=[18563,48299,76075,87779,97789,108289,113049,120509,120889])
    (by decide +kernel) hl hu
  rw [mult_eq] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ (by omega))

set_option exponentiation.threshold 4096 in
theorem high_small_tri : 2^220*(2^220*a 150000^4)<a 4992000 := by
  rw [←table_eq _ (by decide) (by decide),←readTerm_eq (by decide) (by decide) (by decide +kernel)]
  decide +kernel

end A211384Track20
#print axioms A211384Track20.tri_seed_strong
#print axioms A211384Track20.high_cap_three
#print axioms A211384Track20.high_small_tri
