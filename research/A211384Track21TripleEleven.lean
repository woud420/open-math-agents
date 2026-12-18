import A211384Track21TripleFiveScale

/-!
# Comparing growth through 367 percent with tripling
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

private theorem eleven_cap (hi : 0< i ∧ i≤5000000) (hj : 0<y ∧ y≤5000000)
    (ht : i≤t) (hu : u≤y)
    (hc : 0<readTerm i ∧ 0<readTerm y ∧ readTerm y≤2^B*readTerm i) :
    a u≤2^B*a t := by
  rw [readTerm_eq hi.1 hi.2 hc.1.ne',readTerm_eq hj.1 hj.2 hc.2.1.ne'] at hc
  exact (increasing.monotone hu).trans
    (hc.2.2.trans (Nat.mul_le_mul_left _ (increasing.monotone ht)))

theorem start_eleven (hl : 140000≤z) (hu : z≤412500) (hw : 300*u≤1101*z) :
    a u≤2^630*a z := by
  by_cases h : z≤308000
  · exact eleven_cap (i:=140000) (y:=1130500) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  exact eleven_cap (i:=308000) (y:=1515000) (by decide) (by decide)
    (by omega) (by omega) (by decide +kernel)

theorem middle_eleven (hl : 412500≤z) (hu : z≤920000) (hw : 300*u≤1101*z) :
    a u≤2^800*a z := by
  by_cases h : z≤626500
  · exact eleven_cap (i:=412500) (y:=2302500) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  by_cases h : z≤738000
  · exact eleven_cap (i:=626500) (y:=2709500) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  by_cases h : z≤793500
  · exact eleven_cap (i:=738000) (y:=2912500) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  by_cases h : z≤847500
  · exact eleven_cap (i:=793500) (y:=3111000) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  exact eleven_cap (i:=847500) (y:=3377500) (by decide) (by decide)
    (by omega) (by omega) (by decide +kernel)

theorem end_eleven (hl : 920000≤z) (hu : z≤1250000) (hw : 300*u≤1101*z) :
    a u≤2^945*a z := by
  by_cases h : z≤1047500
  · exact eleven_cap (i:=920000) (y:=3846000) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  by_cases h : z≤1134000
  · exact eleven_cap (i:=1047500) (y:=4162500) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  by_cases h : z≤1167500
  · exact eleven_cap (i:=1134000) (y:=4285000) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  exact eleven_cap (i:=1167500) (y:=4594500) (by decide) (by decide)
    (by omega) (by omega) (by decide +kernel)


theorem eleven_low (he : ¬Decrease N) (hn : 3*n≤N) (hl : 9200000≤n) :
    2^630< mult 3 n := by
  apply lt_trans _ (high_three_double he hn (by decide : 1<2300000) hl)
  apply Nat.lt_of_mul_lt_mul_right (a:=a 2300000)
  rw [←mult_eq,←table_eq 2300000 (by decide) (by decide),
    ←readTerm_eq (by decide) (by decide) (by decide +kernel)]
  decide +kernel

theorem eleven_high (he : ¬Decrease N) (hn : 3*n≤N) (hl : 79560000≤n) :
    2^945< mult 3 n := by
  have haux {x m : ℕ} {xs : List ℕ} (hx : 1<x) (hx' : x≤5000000)
      (hm : 0< m ∧ m≤2^3*x) (hl' : 2*2^3*x≤n)
      (hc : ∀ i∈xs, 0< i ∧ i≤5000000 ∧ i∣m)
      (hb : 0<readTerm x ∧ (2^945)^3*readTerm x<jointRead xs) :
      2^945< mult 3 n := by
    have h₀ := high_three_chain he hn hx 3 hl'
    by_contra! hh
    have h₁ := Nat.mul_le_mul_right (a x) (h₀.trans (Nat.pow_le_pow_left hh 3))
    rw [←mult_eq] at h₁
    rw [readTerm_eq (by omega) hx' hb.1.ne'] at hb
    exact hb.2.not_ge ((Nat.le_of_dvd (pos _ hm.1)
      (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2))).trans
        ((increasing.monotone hm.2).trans h₁))
  exact haux (m:=39780000) (xs:=[4972500,4420000,3978000,2340000,3060000,2652000,3315000])
    (by decide : 1<4972500) (by decide) (by decide) hl (by decide) (by decide +kernel)

theorem eleven_compare (he : ¬Decrease N) (hn : 3*n≤N) (hl : 140000≤z)
    (hu : z≤1250000) (hw : 300*u≤1101*z) (hn' : 87*z≤n) :
    a u≤ mult 3 n*a z := by
  by_cases h : z≤412500
  · exact (start_eleven hl h hw).trans (Nat.mul_le_mul_right _ (eleven_low he hn (by omega)).le)
  by_cases h : z≤920000
  · exact (middle_eleven (by omega) h hw).trans (Nat.mul_le_mul_right _ (boosted_late he hn (by omega)).le)
  exact (end_eleven (by omega) hu hw).trans (Nat.mul_le_mul_right _ (eleven_high he hn (by omega)).le)

end A211384Track20
#print axioms A211384Track20.start_eleven
#print axioms A211384Track20.middle_eleven
#print axioms A211384Track20.end_eleven
#print axioms A211384Track20.eleven_low
#print axioms A211384Track20.eleven_high
#print axioms A211384Track20.eleven_compare
