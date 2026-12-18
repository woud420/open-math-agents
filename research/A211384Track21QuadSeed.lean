import A211384Track21Size
import A211384Track21OddBox

/-!
# Three tripling estimates and an upper bound on quadrupling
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

private theorem anchor_q3 {xs : List ℕ} (hu : 0<u ∧ u≤5000000)
    (hm : 0< m ∧ m≤3*u)
    (hc : ∀ i ∈ xs, 0< i ∧ i≤5000000 ∧ i∣m)
    (hb : 0<readTerm u ∧ 2^1100*readTerm u<jointRead xs) :
    2^1100< mult 3 u := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [←mult_eq,←readTerm_eq hu.1 hu.2 hb.1.ne']
  exact hb.2.trans_le ((Nat.le_of_dvd (pos _ hm.1)
    (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2))).trans (increasing.monotone hm.2))

theorem anchors_q3 :
    2^1100< mult 3 3000000 ∧ 2^1100< mult 3 4000000 ∧ 2^1100< mult 3 4620000 := by
  refine ⟨?_,?_,?_⟩
  · exact anchor_q3 (m:=8883000) (xs:=[4441500,2961000,1269000,1776600,189000])
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact anchor_q3 (m:=11970000) (xs:=[3990000,2992500,2394000,1710000,630000])
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact anchor_q3 (m:=13860000) (xs:=[4620000,3465000,2772000,1980000,1260000])
      (by decide) (by decide) (by decide) (by decide +kernel)

private theorem cap_q4 (hi : 0< i ∧ i≤5000000) (hj : 0<4*y ∧ 4*y≤5000000)
    (ht : i≤t) (hu : t≤y)
    (hc : 0<readTerm i ∧ 0<readTerm (4*y) ∧ readTerm (4*y)≤2^1100*readTerm i) :
    mult 4 t≤2^1100 := by
  apply Nat.le_of_mul_le_mul_right _ (pos _ (hi.1.trans_le ht))
  rw [←mult_eq]
  rw [readTerm_eq hi.1 hi.2 hc.1.ne',readTerm_eq hj.1 hj.2 hc.2.1.ne'] at hc
  exact (increasing.monotone (Nat.mul_le_mul_left 4 hu)).trans
    (hc.2.2.trans (Nat.mul_le_mul_left _ (increasing.monotone ht)))

theorem early_q4 (hl : 105105≤t) (hu : t≤1250000) : mult 4 t≤2^1100 := by
  by_cases ha : t≤575662
  · exact cap_q4 (by decide) (by decide) hl ha (by decide +kernel)
  by_cases hb : t≤964125
  · exact cap_q4 (i:=575663) (by decide) (by decide) (by omega) hb (by decide +kernel)
  by_cases hc : t≤1148625
  · exact cap_q4 (i:=964126) (by decide) (by decide) (by omega) hc (by decide +kernel)
  exact cap_q4 (i:=1148626) (by decide) (by decide) (by omega) hu (by decide +kernel)

end A211384Track20
#print axioms A211384Track20.anchors_q3
#print axioms A211384Track20.early_q4
