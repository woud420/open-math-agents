import A211384Track21InteriorHalvingBound

/-!
# Six lower bounds for small flat factors
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


open A211384GreedyTable.Fifth A211384Bit19
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 20000

private theorem small_lower {ds : List ℕ} {m : ℕ}
    (hr : m ≤ r*5000000) (hm : 0< m)
    (hc : ∀ i ∈ ds, 0< i ∧ i≤5000000 ∧ i∣m)
    (hb : 0<readTerm 5000000 ∧ (2^640)^d*readTerm 5000000<jointRead ds) :
    (2^640)^d < mult r 5000000 := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a 5000000)
  rw [←mult_eq,←readTerm_eq (by decide) (by decide) hb.1.ne']
  exact hb.2.trans_le ((Nat.le_of_dvd (pos _ hm)
    (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2))).trans (increasing.monotone hr))

theorem small_lower_5 : (2^640)^3< mult 5 5000000 :=
  small_lower (m:=23940000) (ds:=[4788000,3990000,3420000,2992500,1260000])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem small_lower_7 : (2^640)^4< mult 7 5000000 :=
  small_lower (m:=34650000) (ds:=[4950000,3850000,3465000,3150000,2165625,2887500])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem small_lower_11 (hr : 11≤r) : (2^640)^5< mult r 5000000 :=
  small_lower (m:=54600000) (ds:=[4550000,4200000,3900000,2184000,3640000,3412500,2600000])
    (by omega) (by decide) (by decide +kernel) (by decide +kernel)

theorem small_lower_17 : (2^640)^6< mult 17 5000000 :=
  small_lower (m:=81900000)
    (ds:=[4550000,3276000,3900000,3150000,4095000,2925000,2100000,3412500,2340000])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem small_lower_19 : (2^640)^7< mult 19 5000000 :=
  small_lower (m:=90090000)
    (ds:=[4504500,4290000,4095000,3465000,2002000,2502500,2574000,2730000,3217500,
      2310000,1201200])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end A211384Track20
#print axioms A211384Track20.small_lower_5
#print axioms A211384Track20.small_lower_7
#print axioms A211384Track20.small_lower_11
#print axioms A211384Track20.small_lower_17
#print axioms A211384Track20.small_lower_19
