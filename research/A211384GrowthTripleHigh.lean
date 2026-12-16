import A211384TripleSplitPrime

/-!
# Two finite lower bounds and an upper bound at half the smaller threshold
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

set_option maxHeartbeats 80000000 in
theorem high_seed (hd : 48000 ≤ d) (hu : d ≤ 1664100) :
    2^128 ≤ mult 3 d := by
  have h : 2^128*a d < a (3*d) := triCover_sound
    (xs:=[55691,69767,87329,140699,232049,464099,1123121,1664100])
    (by decide +kernel) hd hu
  rw [mult_eq] at h
  exact (Nat.lt_of_mul_lt_mul_right h).le

set_option maxHeartbeats 80000000 in
theorem wide_seed (hd : 12000 ≤ d) (hu : d ≤ 2500000) :
    2^36 ≤ mult 2 d := by
  have h : 2^36*a d < a (2*d) := sampleCover_sound (δ:=0)
    (xs:=[13481,14039,17289,22259,27719,35489,55691,88739,142505,248975,464099,
      805349,1480919,2500000]) (by decide +kernel) hd hu
  rw [mult_eq] at h
  exact (Nat.lt_of_mul_lt_mul_right h).le

private def highCover (i top : ℕ) : List ℕ → Bool
  | [] => decide (top < i)
  | j::tail => decide (0< i ∧ i≤j ∧ j≤6000 ∧ table5 (2*j)≤2^28*table5 i) &&
       highCover (j+1) top tail

private theorem highCover_sound {i : ℕ} {xs : List ℕ}
    (hc : highCover i 5999 xs=true) (hl : i≤d) (hu : d<6000) :
    a (2*d)≤2^28*a d := by
  induction xs generalizing i with
  | nil => have := of_decide_eq_true (show decide (5999 < i)=true from hc);omega
  | cons j xs ih =>
    rw [highCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hi,hij,hj,hs⟩,hc⟩ := hc
    by_cases h : d≤j
    · rw [table_eq (2*j) (by omega) (by omega),table_eq i (by omega) (by omega)] at hs
      exact (increasing.monotone (show 2*d≤2*j by omega)).trans
        (hs.trans (Nat.mul_le_mul_left _ (increasing.monotone hl)))
    exact ih hc (by omega)

set_option maxHeartbeats 16000000 in
theorem high_cap (hd : 0<d) (hu : d<6000) : mult 2 d≤2^28 := by
  have h := highCover_sound (xs:=[212,874,1748,2711,3644,4424,4844,5252,5567,5999])
    (by decide +kernel) hd hu
  rw [mult_eq] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ hd)

set_option maxHeartbeats 16000000 in
theorem high_ratio : 2^128 * a 48000 ^ 3 ≤ a 1664100 := by
  rw [←table_eq _ (by decide) (by decide),←table_eq 1664100 (by decide) (by decide)]
  decide +kernel

end A211384GrowthTriple
#print axioms A211384GrowthTriple.high_seed
#print axioms A211384GrowthTriple.wide_seed
#print axioms A211384GrowthTriple.high_cap
#print axioms A211384GrowthTriple.high_ratio
