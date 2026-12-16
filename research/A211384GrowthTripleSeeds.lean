import A211384ShortAnyJump
import A211384TriDrop
import A211384TriOnly

/-!
# Finite seeds for propagation of large quotients
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}


def triCover (c i top : ℕ) : List ℕ → Bool
  | [] => decide (top < i)
  | j::tail =>
    decide (0 < i ∧ i ≤ j ∧ j ≤ 1664100 ∧ readTerm j ≠ 0 ∧
        c*readTerm j < readTerm (3*i)) && triCover c (j+1) top tail

theorem triCover_sound {i top c : ℕ} {xs : List ℕ}
    (hc : triCover c i top xs=true) (hl : i ≤ d) (hu : d ≤ top) :
    c*a d < a (3*d) := by
  induction xs generalizing i with
  | nil => have := of_decide_eq_true (show decide (top < i)=true from hc); omega
  | cons j xs ih =>
    rw [triCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hi,hij,hj,hv,hs⟩,hc⟩ := hc
    by_cases h : d ≤ j
    · rw [readTerm_eq (by omega) (by omega) hv,
        readTerm_eq (n:=3*i) (by omega) (by omega) (by omega)] at hs
      exact (Nat.mul_le_mul_left c (increasing.monotone h)).trans_lt
        (hs.trans_le (increasing.monotone (by omega)))
    exact ih hc (by omega)

set_option maxHeartbeats 80000000 in
theorem double_seed (hd : 500 ≤ d) (hu : d ≤ 250000) : 512 ≤ mult 2 d := by
  have h : 511*a d < a (2*d) := sampleCover_sound (δ:=0)
    (xs:=[515,529,551,593,679,759,857,1029,1253,1719,2435,2939,4661,7853,
       13889,27257,51407,87329,158465,250000]) (by decide +kernel) hd hu
  rw [mult_eq] at h
  exact Nat.lt_of_mul_lt_mul_right h

set_option maxHeartbeats 80000000 in
theorem triple_seed (hd : 1290 ≤ d) (hu : d ≤ 1664100) :
    512*511*59 < mult 3 d := by
  have h : 512*511*59*a d < a (3*d) := triCover_sound
    (xs:=[1385,1511,1733,1931,2619,3599,5459,10639,22259,51407,142449,
        374219,1033031,1664100]) (by decide +kernel) hd hu
  rw [mult_eq] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem large_seed : 512*511*59 < a 1000 := by
  rw [←readTerm_eq (n:=1000) (by decide) (by decide) (by decide +kernel)]
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem pow_cap (hu : 2^r < 250) : mult 2 (2^r) ≤ 59 := by
  have hr : r < 8 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at this
    omega
  interval_cases r <;> decide +kernel

end A211384GrowthTriple
#print axioms A211384GrowthTriple.double_seed
#print axioms A211384GrowthTriple.triple_seed
#print axioms A211384GrowthTriple.large_seed
#print axioms A211384GrowthTriple.pow_cap
