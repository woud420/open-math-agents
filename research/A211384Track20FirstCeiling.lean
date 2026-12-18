import A211384Track20FirstSeven

/-!
# Upper estimates for scales two through six below the first large decrease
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
def upperRows (k C i m : ℕ) : List ℕ → Bool
  | [] => decide (m< i)
  | j::tail => decide (0< i ∧ i≤j ∧ i≤2500000 ∧ 0<k*j ∧ k*j≤2500000 ∧
      table5 (k*j)≤C*table5 i) && upperRows k C (j+1) m tail

theorem upperRows_sound {xs : List ℕ} (hc : upperRows k C i m xs=true) (hi : i≤y)
    (hm : y≤ m) : a (k*y)≤C*a y := by
  induction xs generalizing i with
  | nil => have := of_decide_eq_true (show decide (m< i)=true from hc);omega
  | cons j tail ih =>
    rw [upperRows,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,_,hj,hs,ht,hr⟩,hc⟩ := hc
    by_cases h : y≤j
    · rw [table_eq _ hs ht,table_eq i hp hj] at hr
      exact (increasing.monotone (Nat.mul_le_mul_left k h)).trans
        (hr.trans (Nat.mul_le_mul_left _ (increasing.monotone hi)))
    exact ih hc (by omega)

theorem two_cap (hz : 2≤z) (hh : z≤8644) : a (2*z)≤2^36*a z :=
  upperRows_sound (xs:=[428,1469,2954,5132,6149,7559,8139,8644]) (by decide +kernel) hz hh

theorem three_cap (hz : 2≤z) (hh : z≤37939) : a (3*z)≤2^128*a z :=
  upperRows_sound (xs:=[5763,17135,23659,32493,35549,37939]) (by decide +kernel) hz hh

theorem five_cap (hz : 2≤z) (hh : z≤14195) : a (5*z)≤2^128*a z :=
  upperRows_sound (xs:=[3457,8969,12833,13953,14195]) (by decide +kernel) hz hh

theorem six_cap (hz : 2≤z) (hh : z≤10989) : a (6*z)≤2^128*a z :=
  upperRows_sound (xs:=[2881,5914,8567,9281,10694,10989]) (by decide +kernel) hz hh

end A211384Track20
#print axioms A211384Track20.upperRows_sound
#print axioms A211384Track20.two_cap
#print axioms A211384Track20.three_cap
#print axioms A211384Track20.five_cap
#print axioms A211384Track20.six_cap
