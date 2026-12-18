import A211384Track20HalfSquare

/-!
# Finite rows for a higher binary threshold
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
set_option maxHeartbeats 180000000 in
theorem high_seed_two (hl : 120000≤n) (hu : n≤2500000) :
    2^122≤ mult 2 n := by
  have h : 2^122*a n<a (2*n) := sampleCover_sound (δ:=0)
    (xs:=[140699,163169,200969,248975,339149,464099,705431,1130879,1875299,2500000])
    (by decide +kernel) hl hu
  rw [mult_eq] at h
  exact (Nat.lt_of_mul_lt_mul_right h).le

theorem high_cap_two (hl : 2≤n) (hu : n≤105104) : mult 2 n≤2^122 := by
  have h : a (2*n)≤2^122*a n := upperRows_sound
    (xs:=[7559,26162,44369,56489,71609,89099,105104]) (by decide +kernel) hl hu
  rw [mult_eq] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ (by omega))

theorem high_half_two (hl : 1≤n) (hu : n≤60000) : mult 2 n≤2^98 := by
  have h : a (2*n)≤2^98*a n := upperRows_sound
    (xs:=[4514,17159,30524,40949,52898,56909,60000]) (by decide +kernel) hl hu
  rw [mult_eq] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ hl)

set_option exponentiation.threshold 4000 in
theorem high_small_mod : 2^122*a 120000^4<a 2500000 := by
  rw [←table_eq _ (by decide) (by decide),←table_eq _ (by decide) (by decide)]
  decide +kernel

end A211384Track20
#print axioms A211384Track20.high_seed_two
#print axioms A211384Track20.high_cap_two
#print axioms A211384Track20.high_half_two
#print axioms A211384Track20.high_small_mod
