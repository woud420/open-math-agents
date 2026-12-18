import A211384Track21TripleAdvance

/-!
# Tripling at a late row exceeds growth to 31/10 of an early row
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

private theorem early_31 (hi : 0< i ∧ i≤5000000) (hj : 0<y ∧ y≤5000000)
    (ht : i≤t) (hu : u≤y)
    (hc : 0<readTerm i ∧ 0<readTerm y ∧ readTerm y≤2^800*readTerm i) :
    a u≤2^800*a t := by
  rw [readTerm_eq hi.1 hi.2 hc.1.ne',readTerm_eq hj.1 hj.2 hc.2.1.ne'] at hc
  exact (increasing.monotone hu).trans
    (hc.2.2.trans (Nat.mul_le_mul_left _ (increasing.monotone ht)))

theorem boosted_early (hl : 140000≤t) (hu : t≤1250000) (hw : 10*u≤31*t) :
    a u≤2^800*a t := by
  by_cases h : t≤488500
  · exact early_31 (y:=1515000) (by decide) (by decide) hl (by omega) (by decide +kernel)
  by_cases h : t≤769500
  · exact early_31 (i:=488500) (y:=2386000) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  by_cases h : t≤994000
  · exact early_31 (i:=769500) (y:=3081500) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  by_cases h : t≤1112500
  · exact early_31 (i:=994000) (y:=3449000) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  by_cases h : t≤1154500
  · exact early_31 (i:=1112500) (y:=3579000) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  by_cases h : t≤1234500
  · exact early_31 (i:=1154500) (y:=3828500) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)
  exact early_31 (i:=1234500) (y:=4029000) (by decide) (by decide)
    (by omega) (by omega) (by decide +kernel)

theorem boosted_anchor : 2^800< mult 2 4867500 := by
  have hb : 0<readTerm 4867500 ∧
      2^800*readTerm 4867500<jointRead [4867500,3245000,1947000,885000,165000] := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_right (a:=a 4867500)
  rw [←mult_eq,←readTerm_eq (by decide) (by decide) hb.1.ne']
  exact hb.2.trans_le (Nat.le_of_dvd (pos _ (by decide))
    (jointRead_dvd (by decide) ((Nat.zero_le _).trans_lt hb.2)))

theorem boosted_late (he : ¬Decrease N) (hn : 3*n≤N) (hl : 19470000≤n) :
    2^800< mult 3 n :=
  boosted_anchor.trans (high_three_double he hn (by decide) hl)

end A211384Track20
#print axioms A211384Track20.boosted_early
#print axioms A211384Track20.boosted_anchor
#print axioms A211384Track20.boosted_late
