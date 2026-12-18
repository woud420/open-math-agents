import A211384Track20BitPair

/-!
# Checking the shared factor at odd index pairs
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
def pairCheck (i : ℕ) : Bool :=
  let q := 2*i+3
  let x := table5 q
  decide (x%3≠1) || decide (bitResidue (bitGcd x (table5 (2*q)))<2048)

theorem row_check {i : ℕ} (hl : i≤624998) (hc : pairCheck i=true)
    (hu : Bad n) (hs : a (n-1)=2^k) (hk : k.Prime)
    (he : 2∣n) (hq : q.Prime) (hi : q=2*i+3) (hd : q∣n) : False := by
  have h₁ := odd_prime_mod hq (by omega)
  have h₂ := bitResidue_lower hu hs hk he hq (by omega) hd
  simp only [pairCheck,←hi,table_eq q (by omega) (by omega),
    table_eq (2*q) (by omega) (by omega),h₁,ne_eq,not_true_eq_false,
    decide_false,Bool.false_or,decide_eq_true_eq] at hc
  omega

theorem row_first : ∀ i : Fin 4000, pairCheck i.val=true := by decide +kernel

end A211384Track20
#print axioms A211384Track20.row_check
#print axioms A211384Track20.row_first
