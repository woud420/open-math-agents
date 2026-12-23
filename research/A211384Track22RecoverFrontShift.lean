import A211384Track22RecoverFrontFour

/-!
# Translating either factor by any admissible fraction of its size
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.forward (h : FirstTilt n z x y) (hb : z < b)
    (hu : 2*b ≤ u) (hv : 3*b ≤ v) (ht : u*v < (n+1)*b) :
    a u * a v * a z < a x * a y * a b := by
  have hh := Nat.mul_le_mul_right (a z) (h.beyond hb hu hv ht)
  rw [Nat.mul_right_comm (a n)] at hh
  exact hh.trans_lt (Nat.mul_lt_mul_of_pos_right h.loss (positive (by omega)))

theorem FirstTilt.future_left (h : FirstTilt n z x y)
    (hb : z < b) (hy : 3*b ≤ y) (hu : 2*b ≤ u) (hs : u*z ≤ x*b) :
    a u * a z < a x * a b := by
  have hz := h.base
  have ht : u*y < (n+1)*b := by
    have hh := Nat.mul_le_mul_right y hs
    rw [Nat.mul_right_comm u,Nat.mul_right_comm x] at hh
    have hg := hh.trans_lt (Nat.mul_lt_mul_of_pos_right h.fit (by omega))
    rw [Nat.mul_right_comm (n+1)] at hg
    exact Nat.lt_of_mul_lt_mul_right hg
  have hi := h.forward hb hu hy ht
  rw [Nat.mul_right_comm (a u),Nat.mul_right_comm (a x)] at hi
  exact Nat.lt_of_mul_lt_mul_right hi

theorem FirstTilt.future_right (h : FirstTilt n z x y)
    (hb : z < b) (hx : 2*b ≤ x) (hv : 3*b ≤ v) (hs : v*z ≤ y*b) :
    a v * a z < a y * a b := by
  have hz := h.base
  have ht : x*v < (n+1)*b := by
    have hh := Nat.mul_le_mul_left x hs
    rw [← Nat.mul_assoc,← Nat.mul_assoc x y] at hh
    have hg := hh.trans_lt (Nat.mul_lt_mul_of_pos_right h.fit (by omega))
    rw [Nat.mul_right_comm (n+1)] at hg
    exact Nat.lt_of_mul_lt_mul_right hg
  have hi := h.forward hb hx hv ht
  rw [Nat.mul_assoc,Nat.mul_assoc (a x) (a y)] at hi
  exact Nat.lt_of_mul_lt_mul_left hi

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.forward
#print axioms A211384Rounding.LastFall.FirstTilt.future_left
#print axioms A211384Rounding.LastFall.FirstTilt.future_right
