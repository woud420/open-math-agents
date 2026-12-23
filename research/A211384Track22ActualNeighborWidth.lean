import A211384Track22ActualNeighborFull

/-!
# Bounding both sides of a growth interval by the greedy recurrence
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem prefix_greedy (hx : 2 ≤ x) (w : ℕ) :
    a (x+w) ≤ a x + accumulated modulus x w := by
  induction w with
  | zero => simp [accumulated]
  | succ w ih =>
    have hh := step_le (show 3 ≤ x+w+1 by omega)
    rw [Nat.add_sub_cancel] at hh
    unfold accumulated at *
    rw [sum_range_succ,show x+w.succ=x+w+1 by omega]
    omega

theorem prefix_fee (he : ¬ Earlier n) (x w : ℕ) :
    a x + accumulated (fee n) x w ≤ a (x+w) := by
  induction w with
  | zero => simp [accumulated]
  | succ w ih =>
    have hh := fee_bound he (x+w)
    unfold accumulated at *
    rw [sum_range_succ,show x+w.succ=x+w+1 by omega]
    omega

theorem prefix_descent (hx : 2 ≤ x)
    (hl : b*(a x + accumulated modulus x w) < a (p*(x+w)))
    (hu : a (p*(x+w)) < (b+1)*(a x + accumulated (fee n) x w)) :
    Earlier n := by
  by_contra he
  have hv := (Nat.mul_le_mul_left b (prefix_greedy hx w)).trans_lt hl
  have hh := hu.trans_le (Nat.mul_le_mul_left _ (prefix_fee he x w))
  rw [←quot p (x+w)] at hv hh
  have := Nat.lt_of_mul_lt_mul_right hv
  have := Nat.lt_of_mul_lt_mul_right hh
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prefix_greedy
#print axioms A211384Rounding.LastFall.prefix_fee
#print axioms A211384Rounding.LastFall.prefix_descent
