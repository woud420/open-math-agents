import A211384Track21InteriorThreeMod

/-!
# Lower bounds from four large common multiples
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

private theorem flat_lower {ds : List ℕ} {m : ℕ}
    (hr : m ≤ r*5000000) (hm : 0< m)
    (hc : ∀ i ∈ ds, 0< i ∧ i≤5000000 ∧ i∣m)
    (hb : 0<readTerm 5000000 ∧ (2^605)^d*readTerm 5000000<jointRead ds) :
    (2^605)^d < mult r 5000000 := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a 5000000)
  rw [←mult_eq,←readTerm_eq (by decide) (by decide) hb.1.ne']
  exact hb.2.trans_le ((Nat.le_of_dvd (pos _ hm)
    (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2))).trans (increasing.monotone hr))

theorem flat_lower_8 (hr : 21≤r) : (2^605)^8< mult r 5000000 :=
  flat_lower (m:=103740000)
    (ds:=[4940000,3990000,4322500,2730000,2074800,2964000,3705000,2660000,1383200,
      2593500,3458000,1820000])
    (by omega) (by decide) (by decide +kernel) (by decide +kernel)

theorem flat_lower_9 (hr : 27≤r) : (2^605)^9< mult r 5000000 :=
  flat_lower (m:=131670000)
    (ds:=[4702500,3990000,3465000,2926000,2394000,4389000,3657500,3762000,2090000,
      2992500,1053360,1645875,1710000])
    (by omega) (by decide) (by decide +kernel) (by decide +kernel)

theorem flat_lower_10 (hr : 37≤r) : (2^605)^10< mult r 5000000 :=
  flat_lower (m:=180180000)
    (ds:=[4620000,4504500,4290000,4095000,4004000,3276000,1980000,2502500,1441440,
      3465000,1820000,3217500])
    (by omega) (by decide) (by decide +kernel) (by decide +kernel)

theorem flat_lower_14 (hr : 125≤r) : (2^605)^14< mult r 5000000 :=
  flat_lower (m:=622440000)
    (ds:=[4940000,4788000,4680000,4322500,4446000,3640000,4095000,1659840,3990000,
      3420000,3192000,2520000,1945125,3458000])
    (by omega) (by decide) (by decide +kernel) (by decide +kernel)

theorem flat_binary_cap (ht : 2450000≤t) (hu : t≤2500000) :
    mult 2 t≤2^605 := by
  have hh : a (2*t)≤2^605*a t := ceilRows_sound (xs:=[2500000]) (by decide +kernel) ht hu
  rw [mult_eq] at hh
  exact Nat.le_of_mul_le_mul_right hh (pos _ (by omega))

end A211384Track20
#print axioms A211384Track20.flat_lower_8
#print axioms A211384Track20.flat_lower_9
#print axioms A211384Track20.flat_lower_10
#print axioms A211384Track20.flat_lower_14
#print axioms A211384Track20.flat_binary_cap
