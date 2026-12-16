import A211384MidOddTransfer

/-!
# Large multipliers from divisibility at finite indices
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

def partialBlock (t : ℕ) : List ℕ → ℕ
  | [] => readTerm t
  | x::xs => (readTerm x).lcm (partialBlock t xs)

private theorem block_dvd {t : ℕ} (ht : 0<t) (hu : t≤5000000) {xs : List ℕ}
    (hc : ∀ i ∈ xs, 0< i ∧ i ≤ 5000000 ∧ i∣k*t)
    (hb : 0<partialBlock t xs) : partialBlock t xs ∣ a (k*t) := by
  induction xs with
  | nil =>
    rw [partialBlock] at hb ⊢
    rw [readTerm_eq ht hu hb.ne']
    exact term_dvd (dvd_mul_left ..)
  | cons x xs ih =>
    rw [partialBlock] at hb ⊢
    have hx : readTerm x≠0 := by intro h;rw [h,Nat.lcm_zero_left] at hb;omega
    have hx' : 0<partialBlock t xs := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.lcm_zero_right] at hb
      omega
    obtain ⟨h₁,h₂,h₃⟩ := hc x (by simp)
    rw [readTerm_eq h₁ h₂ hx]
    exact Nat.lcm_dvd (term_dvd h₃) (ih (fun i hi => hc i (List.mem_cons_of_mem _ hi)) hx')

theorem partial_block (hk : 0<k) (ht : 0<x) (hu : x≤5000000) {xs : List ℕ}
    (hc : ∀ i ∈ xs, 0< i ∧ i ≤ 5000000 ∧ i∣k*x)
    (hb : 2^B*readTerm x<partialBlock x xs) : 2^B < mult k x := by
  have hd : readTerm x≠0 := by
    intro hz
    have h : partialBlock x xs=0 := by
      clear hc hb
      induction xs with
      | nil => exact hz
      | cons i xs ih => rw [partialBlock,ih,Nat.lcm_zero_right]
    omega
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  rw [←mult_eq,←readTerm_eq ht hu hd]
  exact hb.trans_le (Nat.le_of_dvd (pos _ (Nat.mul_pos hk ht)) (block_dvd ht hu hc (by omega)))

set_option maxHeartbeats 180000000

theorem odd_33 : 2^6761 < mult 33 4914000 :=
  partial_block (xs:=[4504500,4158000,3861000,3685500,3118500,3003000,2574000,2494800,2316600,2162160,
      2106000,2027025,2002000,1801800,1782000,1621620,1544400,1474200,1447875,1351350,
      1297296,1201200,1134000,926640,589680])
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem odd_91 : 2^10797 < mult 91 4554000 :=
  partial_block (xs:=[4933500,4504500,4186000,3542000,3289000,3139500,3003000,2898000,2691000,2656500,
      2574000,2368080,2354625,2302300,2125200,2072070,2002000,1992375,1973400,1883700,
      1841840,1801800,1794000,1726725,1657656,1638000,1593900,1506960,1480050,1386000,
      1381380,1315600,1275120,1255800,1201200,1105104,1076400,720720])
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem odd_117 : 2^11351 < mult 117 4620000 :=
  partial_block (xs:=[4914000,4504500,4290000,4158000,4095000,4004000,3861000,3780000,3510000,3465000,
      3276000,3217500,3003000,2970000,2860000,2772000,2730000,2574000,2502500,2413125,
      2402400,2340000,2162160,1980000,1965600,1876875,1820000,1801800,1716000,1663200,
      1544400,1535625,1441440,1404000,1351350,1299375,1188000,1029600,864864,617760])
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end A211384Short.Mid
#print axioms A211384Short.Mid.odd_33
#print axioms A211384Short.Mid.odd_91
#print axioms A211384Short.Mid.odd_117
