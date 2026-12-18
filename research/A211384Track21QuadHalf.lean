import A211384Track21QuadPrime
import A211384Track21Exclude

/-!
# Triple comparisons after halving the aligned width
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}

open A211384GreedyTable.Fifth
set_option exponentiation.threshold 5000
set_option maxHeartbeats 200000000

private theorem mid_low {xs : List ℕ} (hu : 0<u ∧ u≤5000000)
    (hm : 0< m ∧ m≤3*t)
    (ht : t≤u) (hc : ∀ i ∈ xs, 0< i ∧ i≤5000000 ∧ i∣m)
    (hb : 0<readTerm u ∧ 2^800*readTerm u<jointRead xs) :
    2^800< mult 3 t := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a t)
  rw [←mult_eq]
  rw [readTerm_eq hu.1 hu.2 hb.1.ne'] at hb
  apply (Nat.mul_le_mul_left _ (increasing.monotone ht)).trans_lt
  exact hb.2.trans_le ((Nat.le_of_dvd (pos _ hm.1)
    (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2))).trans (increasing.monotone hm.2))

private theorem mid_cap (hi : 0< i ∧ i≤5000000) (hj : 0<3*y ∧ 3*y≤5000000)
    (ht : i≤t) (hu : t≤y)
    (hc : 0<readTerm i ∧ 0<readTerm (3*y) ∧ readTerm (3*y)≤2^800*readTerm i) :
    mult 3 t≤2^800 := by
  apply Nat.le_of_mul_le_mul_right _ (pos _ (hi.1.trans_le ht))
  rw [←mult_eq]
  rw [readTerm_eq hi.1 hi.2 hc.1.ne',readTerm_eq hj.1 hj.2 hc.2.1.ne'] at hc
  exact (increasing.monotone (Nat.mul_le_mul_left 3 hu)).trans
    (hc.2.2.trans (Nat.mul_le_mul_left _ (increasing.monotone ht)))


theorem early_q3 (hl : 105105≤t) (hu : t≤1250000) : mult 3 t≤2^800 := by
  by_cases ha : t≤493639
  · exact mid_cap (by decide) (by decide) hl ha (by decide +kernel)
  by_cases hb : t≤795339
  · exact mid_cap (i:=493640) (by decide) (by decide) (by omega) hb (by decide +kernel)
  by_cases hc : t≤1037000
  · exact mid_cap (i:=795340) (by decide) (by decide) (by omega) hc (by decide +kernel)
  by_cases hd : t≤1193000
  · exact mid_cap (i:=1037001) (by decide) (by decide) (by omega) hd (by decide +kernel)
  exact mid_cap (i:=1193001) (by decide) (by decide) (by omega) hu (by decide +kernel)

theorem mid_q3 (hl : 2470000≤t) (hu : t≤3125000) : 2^800< mult 3 t := by
  exact mid_low (m:=7410000) (xs:=[3705000,2470000,1482000,570000,390000])
    (by decide) (by omega) hu (by decide) (by decide +kernel)

end A211384Track20
#print axioms A211384Track20.early_q3
#print axioms A211384Track20.mid_q3
