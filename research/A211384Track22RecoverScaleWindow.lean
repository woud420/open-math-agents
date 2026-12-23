import A211384Track22RecoverScaleCeiling

/-!
# The full gain on the right is charged to the left times an intermediate term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.window (h : BestTie n z x y)
    (hi : 2*z ≤ i) (hl : i < x) (ht : y ≤ t)
    (he : i*t < (n+1)*z)
    (hb : z < b) (hv : 2*b ≤ t) (hy : 3*b ≤ y)
    (hg : t*y < (n+1)*b) :
    (a t-a y)*a z < (a x-a i)*a b := by
  have hh := h.best i t hi (h.right.trans ht) he
  exact shift_price (strict_index hl) hh (h.right_ceiling hb hv hy hg)

theorem BestTie.window_base (h : BestTie n z x y)
    (hi : 2*z ≤ i) (hl : i < x) (ht : y ≤ t)
    (he : i*t < (n+1)*z)
    (hb : z < b) (hy : 3*b ≤ y) (hg : t*z ≤ x*b) :
    (a t-a y)*a z < (a x-a i)*a b := by
  apply h.window hi hl ht he hb (by omega) hy
  have hh := Nat.mul_le_mul_right y hg
  rw [Nat.mul_right_comm,Nat.mul_right_comm x] at hh
  have hv := hh.trans_lt (Nat.mul_lt_mul_of_pos_right h.fit (by omega : 0 < b))
  rw [Nat.mul_right_comm (n+1)] at hv
  exact Nat.lt_of_mul_lt_mul_right hv

theorem BestTie.window_force (h : BestTie n z x y)
    (hi : 2*z ≤ i) (hl : i < x) (ht : y ≤ t)
    (he : i*t < (n+1)*z)
    (hb : z < b) (hy : 3*b ≤ y) (hg : t*z ≤ x*b)
    (hc : (a x-a i)*a b ≤ accumulated (fee n) y (t-y)*a z) :
    Earlier n := by
  have hh := h.window_base hi hl ht he hb hy hg
  by_contra hn
  have ha := prefix_fee hn y (t-y)
  rw [Nat.add_sub_of_le ht] at ha
  exact hh.not_ge (hc.trans (Nat.mul_le_mul_right _ (by omega)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.window
#print axioms A211384Rounding.LastFall.BestTie.window_base
#print axioms A211384Rounding.LastFall.BestTie.window_force
