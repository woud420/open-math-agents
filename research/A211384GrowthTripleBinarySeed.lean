import A211384GrowthTripleSevere

/-!
# Testing the rapid decrease in the binary quotient through 1,250,000
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}


def binaryCover (i top : ℕ) : List ℕ → Bool
  | [] => decide (top< i)
  | j::tail =>
    decide (0< i ∧ i≤j ∧ j≤1250000 ∧ readTerm (2*j)≠0 ∧
      readTerm (2*j)^2≤72*(readTerm (4*i)*readTerm i)) && binaryCover (j+1) top tail

theorem binaryCover_sound {i top : ℕ} {xs : List ℕ}
    (hc : binaryCover i top xs=true) (hl : i≤d) (hu : d≤top) :
    a (2*d)^2 ≤ 72*(a (4*d)*a d) := by
  induction xs generalizing i with
  | nil => have := of_decide_eq_true (show decide (top< i)=true from hc); omega
  | cons j xs ih =>
    rw [binaryCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hi,hij,hj,hv,hs⟩,hc⟩ := hc
    by_cases h : d≤j
    · have h₀ : 0<readTerm (4*i) ∧ 0<readTerm i := by
        have := Nat.pos_of_mul_pos_left ((pow_pos (show 0<readTerm (2*j) by omega) 2).trans_le hs)
        exact ⟨Nat.pos_of_mul_pos_right this,Nat.pos_of_mul_pos_left this⟩
      rw [readTerm_eq (by omega) (by omega) hv,
        readTerm_eq (n:=4*i) (by omega) (by omega) h₀.1.ne',
        readTerm_eq (n:=i) (by omega) (by omega) h₀.2.ne'] at hs
      exact (Nat.pow_le_pow_left (increasing.monotone (show 2*d≤2*j by omega)) 2).trans
        (hs.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (increasing.monotone (show 4*i≤4*d by omega)) (increasing.monotone hl))))
    exact ih hc (by omega)

set_option maxHeartbeats 100000000 in
theorem no_severe (hd : 1000≤d) (hu : d≤1250000) :
    mult 2 d ≤ 72*mult 2 (2*d) := by
  have h := binaryCover_sound
    (xs:=[1217,1441,1847,2330,2729,3054,4064,4982,5999,7559,8644,10499,11304,
      13649,17159,17744,22889,26207,27845,34814,35489,43499,52469,55859,
      61739,71609,89099,105104,115361,131669,146684,180764,188369,221594,246329,
      275309,324104,363659,398474,463679,510509,570569,582854,684419,757679,
      851234,945629,1111109,1193009,1250000]) (by decide +kernel) hd hu
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (by omega : 0<d))
    (pos _ (by omega : 0<2*d)))
  rw [←mul_assoc,←mult_eq,←sq]
  exact h.trans_eq (by rw [show 4*d=2*(2*d) by omega,mult_eq 2 (2*d)];ring)

end A211384GrowthTriple
#print axioms A211384GrowthTriple.no_severe
