import A211384Track20FirstBoxes

/-!
# Square growth through the finite range of the first decrease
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
def squareRows (i m : ℕ) : List ℕ → Bool
  | [] => decide (m< i)
  | j::tail => decide (0< i ∧ i≤j ∧ j≤2500000 ∧ 7*i≤2500000 ∧
      table5 j^2≤table5 (7*i)) && squareRows (j+1) m tail

theorem squareRows_sound {xs : List ℕ} (hc : squareRows i m xs=true) (hi : i≤y)
    (hm : y≤ m) : a y^2≤a (7*y) := by
  induction xs generalizing i with
  | nil => have := of_decide_eq_true (show decide (m< i)=true from hc);omega
  | cons j tail ih =>
    rw [squareRows,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,hj,hj',hs,ht⟩,hc⟩ := hc
    by_cases h : y≤j
    · rw [table_eq j (by omega) hj',table_eq _ (by omega) hs] at ht
      exact (Nat.pow_le_pow_left (increasing.monotone h) 2).trans
        (ht.trans (increasing.monotone (by omega)))
    exact ih hc (by omega)

theorem seven_square (hy : 2≤y) (hh : y≤180599) : a y^2≤a (7*y) :=
  squareRows_sound (xs:=[4,10,17,27,44,68,99,131,163,223,272,349,445,629,769,889,1241,
    1577,1931,2631,3869,5411,8849,12809,20999,35489,64169,106889,180599])
    (by decide +kernel) hy hh

theorem First.seven (h : First p q z) (hp : 7≤p) (hq : p≤q) :
    180599<q*z := by
  by_contra! hh
  have hz := h.hz
  have h₀ := Nat.mul_le_mul_right z hq
  have h₁ := Nat.le_mul_of_pos_left z h.hq.pos
  have h₂ := seven_square (by omega : 2≤q*z) hh
  have h₃ := (Nat.mul_le_mul_right (a (q*z)) (increasing.monotone h₀))
  rw [←sq] at h₃
  have h₄ := (h₃.trans h₂).trans (increasing.monotone (Nat.mul_le_mul_right _ hp))
  have h₅ := Nat.mul_le_mul_right (a (q*z))
    (Nat.le_mul_of_pos_right (mult p z) (pos _ (by omega : 0<z)))
  rw [←mult_eq p z] at h₅
  rw [mult_eq p (q*z)] at h₄
  exact h.hd.not_ge (Nat.le_of_mul_le_mul_right (h₅.trans h₄) (pos _ (by omega)))

end A211384Track20
#print axioms A211384Track20.squareRows_sound
#print axioms A211384Track20.seven_square
#print axioms A211384Track20.First.seven
