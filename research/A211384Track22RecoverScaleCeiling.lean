import A211384Track22RecoverScaleInterval

/-!
# A strict upper bound on every admissible right interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.right_ceiling (h : BestTie n z x y)
    (hb : z < b) (ht : 2*b ≤ t) (hy : 3*b ≤ y)
    (hg : t*y < (n+1)*b) :
    a t*a z < a x*a b := by
  have hz := h.after_two
  have hc := Nat.mul_lt_mul_of_pos_right (h.larger hb ht hy hg) (positive (by omega : 0 < z))
  rw [Nat.mul_right_comm (a n)] at hc
  have he := hc.trans_le (Nat.mul_le_mul_right _ h.contact)
  rw [Nat.mul_right_comm (a t),Nat.mul_right_comm (a x)] at he
  exact Nat.lt_of_mul_lt_mul_right he

theorem shift_price (hi : i < x) (he : i*t ≤ x*y)
    (ht : t*z < x*b) :
    (t-y)*z < (x-i)*b := by
  have hg := Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < x-i)
  have hh : x*(t-y) ≤ (x-i)*t := by
    rw [Nat.mul_sub,Nat.sub_mul];omega
  have ha := Nat.mul_le_mul_right z hh
  rw [Nat.mul_assoc x,Nat.mul_assoc (x-i)] at ha
  rw [Nat.mul_right_comm t,Nat.mul_right_comm x,Nat.mul_comm t (x-i),
    Nat.mul_assoc x] at hg
  rw [Nat.mul_assoc (x-i)] at hg
  exact Nat.lt_of_mul_lt_mul_left (ha.trans_lt hg)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.right_ceiling
#print axioms A211384Rounding.LastFall.shift_price
