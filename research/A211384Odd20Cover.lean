import A211384Odd20Wide

namespace A211384Odd20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 500

set_option maxRecDepth 120000
variable {d p q r t k x y z i u v m n : ℕ}


private def cover (lo : ℕ) : List ℕ → Bool
  | [] => decide (270002<lo)
  | i::rest => decide (0<lo ∧ lo≤ i ∧ i≤270002 ∧ table5 (2*i) ≤ 2^202*table5 lo) &&
       cover (i+1) rest

private theorem sound {lo : ℕ} {xs : List ℕ} (hc : cover lo xs=true)
    (hl : lo≤x) (hu : x≤270002) : a (2*x)≤2^202*a x := by
  induction xs generalizing lo with
  | nil => have := of_decide_eq_true (show decide (270002<lo)=true from hc);omega
  | cons i xs ih =>
    rw [cover,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hi,hij,hj,hs⟩,hc⟩ := hc
    by_cases h : x≤ i
    · rw [table_eq (2*i) (by omega) (by omega),table_eq lo (by omega) (by omega)] at hs
      exact (increasing.monotone (show 2*x≤2*i by omega)).trans
        (hs.trans (Nat.mul_le_mul_left _ (increasing.monotone hl)))
    exact ih hc (by omega)

theorem cap202 (hx : 0<x) (hu : x≤270002) : mult 2 x≤2^202 := by
  have h := sound (lo:=1)
    (xs:=[20001,64001,112001,160001,176001,184001,192001,208001,224001,232001,240001,256001,263001,264001,270002])
    (by decide +kernel) hx hu
  rw [mult_eq] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ hx)

theorem seed600 : 2^325 ≤ mult 2 600001 := by
  have hm : 2^325*a 600001 ≤ a (2*600001) := by
    rw [←table_eq 600001 (by decide) (by decide),
      ←table_eq (2*600001) (by decide) (by decide)]
    decide +kernel
  rw [mult_eq] at hm
  exact Nat.le_of_mul_le_mul_right hm (pos _ (by decide))

theorem seed135 : 2^159 ≤ mult 2 135001 := by
  have hm : 2^159*a 135001 ≤ a (2*135001) := by
    rw [←table_eq 135001 (by decide) (by decide),
      ←table_eq (2*135001) (by decide) (by decide)]
    decide +kernel
  rw [mult_eq] at hm
  exact Nat.le_of_mul_le_mul_right hm (pos _ (by decide))

end A211384Odd20
#print axioms A211384Odd20.cap202
#print axioms A211384Odd20.seed600
#print axioms A211384Odd20.seed135
