import A211384Track21TripleThreeLong

/-!
# Quadrupling stays below late tripling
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

private theorem cap₄ (hi : 0< i ∧ i≤5000000) (hj : 0<y ∧ y≤5000000)
    (ht : i≤t) (hu : 4*t≤y)
    (hc : 0<readTerm i ∧ 0<readTerm y ∧ readTerm y≤2^B*readTerm i) :
    a (4*t)≤2^B*a t := by
  rw [readTerm_eq hi.1 hi.2 hc.1.ne',readTerm_eq hj.1 hj.2 hc.2.1.ne'] at hc
  exact (increasing.monotone hu).trans
    (hc.2.2.trans (Nat.mul_le_mul_left _ (increasing.monotone ht)))

theorem short_four (hl : 140000≤t) (hu : t≤575500) : a (4*t)≤2^800*a t := by
  by_cases h : t≤378500
  · exact cap₄ (y:=1515000) (by decide) (by decide) hl (by omega) (by decide +kernel)
  exact cap₄ (i:=378500) (y:=2302500) (by decide) (by decide) (by omega) (by omega)
    (by decide +kernel)

theorem middle_four (hl : 575500≤t) (hu : t≤913000) : a (4*t)≤2^915*a t := by
  by_cases h : t≤712000
  · exact cap₄ (y:=2848500) (by decide) (by decide) hl (by omega) (by decide +kernel)
  by_cases h : t≤848000
  · exact cap₄ (i:=712000) (y:=3392500) (by decide) (by decide) (by omega) (by omega)
      (by decide +kernel)
  exact cap₄ (i:=848000) (y:=3652000) (by decide) (by decide) (by omega) (by omega)
    (by decide +kernel)

theorem final_four (hl : 913000≤t) (hu : t≤1250000) : a (4*t)≤2^1040*a t := by
  by_cases h : t≤1040500
  · exact cap₄ (y:=4162500) (by decide) (by decide) hl (by omega) (by decide +kernel)
  by_cases h : t≤1148500
  · exact cap₄ (i:=1040500) (y:=4594500) (by decide) (by decide) (by omega) (by omega)
      (by decide +kernel)
  by_cases h : t≤1207500
  · exact cap₄ (i:=1148500) (y:=4830000) (by decide) (by decide) (by omega) (by omega)
      (by decide +kernel)
  exact cap₄ (i:=1207500) (y:=5000000) (by decide) (by decide) (by omega) (by omega)
    (by decide +kernel)

theorem long_four (he : ¬Decrease N) (hn : 3*n≤N) (hl : 140000≤z) (hu : z≤1250000)
    (h₀ : 19470000≤n) (h₁ : 575500≤z → 69304000≤n) (h₂ : 913000≤z → 138608000≤n) :
    a (4*z)≤ mult 3 n*a z := by
  by_cases h : z≤575500
  · exact (short_four hl h).trans (Nat.mul_le_mul_right _ (boosted_late he hn h₀).le)
  by_cases h : z≤913000
  · exact (middle_four (by omega) h).trans
      (Nat.mul_le_mul_right _ (middle_three he hn (h₁ (by omega))).le)
  exact (final_four (by omega) hu).trans
    (Nat.mul_le_mul_right _ (final_three he hn (h₂ (by omega))).le)

end A211384Track20
#print axioms A211384Track20.short_four
#print axioms A211384Track20.middle_four
#print axioms A211384Track20.final_four
#print axioms A211384Track20.long_four
