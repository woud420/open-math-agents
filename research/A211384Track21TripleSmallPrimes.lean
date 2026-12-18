import A211384Track21TripleFourFloor
import A211384Track21TripleRepeated

/-!
# A lower bound when one prime is three or five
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

theorem large_four (he : ¬Decrease N) (hn : 4*n≤N)
    (hl : 13650000≤n) : 2^1340< mult 4 n := by
  apply lt_trans _ (high_four_triple he hn (by decide : 1<4550000) hl)
  have hb : 0<readTerm 4550000 ∧
      2^1340*readTerm 4550000<jointRead [4550000,3412500,2730000,1950000,1050000] := by
    decide +kernel
  apply Nat.lt_of_mul_lt_mul_right (a:=a 4550000)
  rw [←mult_eq,←readTerm_eq (by decide) (by decide) hb.1.ne']
  exact hb.2.trans_le (Nat.le_of_dvd (pos _ (by decide))
    (jointRead_dvd (by decide) ((Nat.zero_le _).trans_lt hb.2)))

private theorem cap₅ (hi : 0< i ∧ i≤5000000) (hj : 0<y ∧ y≤5000000)
    (ht : i≤t) (hu : 5*t≤y)
    (hc : 0<readTerm i ∧ 0<readTerm y ∧ readTerm y≤2^1340*readTerm i) :
    a (5*t)≤2^1340*a t := by
  rw [readTerm_eq hi.1 hi.2 hc.1.ne',readTerm_eq hj.1 hj.2 hc.2.1.ne'] at hc
  exact (increasing.monotone hu).trans
    (hc.2.2.trans (Nat.mul_le_mul_left _ (increasing.monotone ht)))

theorem small_five (hl : 140000≤t) (hu : t≤1000000) :
    a (5*t)≤2^1340*a t := by
  by_cases h : t≤626000
  · exact cap₅ (y:=3130000) (by decide) (by decide) hl (by omega) (by decide +kernel)
  by_cases h : t≤937500
  · exact cap₅ (i:=626000) (y:=4689500) (by decide) (by decide) (by omega) (by omega)
      (by decide +kernel)
  exact cap₅ (i:=937500) (y:=5000000) (by decide) (by decide) (by omega) (by omega)
    (by decide +kernel)

theorem First.five_large (h : First 5 q z) (hq : 96≤q) : 1000000<z := by
  by_contra! hh
  have hz := h.five_floor le_rfl (by omega)
  have hl := (by decide : 13650000≤96*142643).trans (Nat.mul_le_mul hq hz)
  have hw : 4*(q*z)≤5*q*z := by rw [mul_assoc];omega
  have h₀ := large_four h.prior hw hl
  have h₁ := increasing.monotone (show 4*(q*z)≤5*(q*z) by omega)
  rw [mult_eq,mult_eq 5] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega : 0<q*z))
  have h₃ := Nat.mul_lt_mul_of_pos_right ((h₀.trans_le h₂).trans h.hd) (pos _ (by omega : 0<z))
  rw [←mult_eq] at h₃
  exact h₃.not_ge (small_five (by omega) hh)

theorem TopBase.three_large (h : TopBase 3 q z) (hq : 162≤q) : 1250000<z := by
  by_contra! hh
  have hz := h.ternary_floor
  have hl := (by decide : 19470000≤162*120890).trans (Nat.mul_le_mul hq hz)
  have hw : 3*(q*z)≤3*q*z := le_of_eq (mul_assoc ..).symm
  exact (boosted_late h.prior hw hl).not_ge (h.hd.le.trans (early_q3 (by omega) hh))

end A211384Track20
#print axioms A211384Track20.large_four
#print axioms A211384Track20.small_five
#print axioms A211384Track20.First.five_large
#print axioms A211384Track20.TopBase.three_large
