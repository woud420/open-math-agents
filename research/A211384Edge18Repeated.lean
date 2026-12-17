import A211384Edge18Local

/-!
# Relative descent across arbitrarily many factors of four
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem repeated_four (hy : 100≤y) (ho : 4^i*y≤x) (hi : 0< i) (he : ¬Earlier (2*x)) :
    28^i*a (2*y)<a (2*x) := by
  have hw (j : ℕ) (hj : 4^j*y≤x) : 28^j*a (2*y)≤a (2*(4^j*y)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc] at hj
      have ht := Nat.le_mul_of_pos_left y (by positivity : 0<4^j)
      have hh := twenty_eight (by omega : 200≤2*(4^j*y))
        (fun ⟨n,hn,hb⟩ => he ⟨n,by omega,hb⟩)
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc,mul_left_comm 2 4]
      exact (Nat.mul_le_mul_left 28 (ih (by omega))).trans hh.le
  cases i with
  | zero => omega
  | succ j =>
    rw [pow_succ',mul_assoc] at ho
    have ht := Nat.le_mul_of_pos_left y (by positivity : 0<4^j)
    have hh := twenty_eight (by omega : 200≤2*(4^j*y))
      (fun ⟨n,hn,hb⟩ => he ⟨n,by omega,hb⟩)
    rw [pow_succ',mul_assoc]
    exact ((Nat.mul_le_mul_left 28 (hw j (by omega))).trans_lt hh).trans_le
      (increasing.monotone (by omega))

end A211384Edge18
#print axioms A211384Edge18.repeated_four
