import A211384Track22RecoverGridCommon

/-!
# Moving one factor up while shortening the other interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.side (h : FirstTilt n z x y)
    (hv : 3*z ≤ y-t) (hu : (x+k)*(y-t) < n*z) :
    (a (x+k)-a x)*a (y-t) + (a n-a (n-1))*a z <
      a x*(a y-a (y-t)) := by
  have hn := h.floor
  have hz := h.base
  have hx := h.left
  have hh := h.previous hz (by omega : 2*z ≤ x+k) hv (by omega : n-1 < n)
    (by rwa [Nat.sub_add_cancel (by omega)])
  have hf := h.loss
  have hm := Nat.mul_le_mul_right (a (y-t)) (term_mono (by omega : x ≤ x+k))
  have hp := Nat.mul_le_mul_right (a z) (term_mono (Nat.sub_le n 1))
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_sub]
  omega

theorem FirstTilt.binary_side (h : FirstTilt n z (2*z) y)
    (hk : 0 < k) (hy : 3*z+2*k ≤ y) (hl : y ≤ 4*z) :
    (a (2*z+k)-a (2*z))*a (y-2*k) + (a n-a (n-1))*a z <
      a (2*z)*(a y-a (y-2*k)) := by
  have hn := (h.binary (by omega)).1
  refine h.side (by omega) ?_
  rw [hn,Nat.mul_sub,Nat.add_mul,Nat.mul_right_comm 2 z y]
  have hh := Nat.mul_le_mul_left k hl
  have hd := Nat.mul_pos hk hk
  have hz := h.base
  have hh' := Nat.mul_pos (show 0 < 2*y by omega) (show 0 < z by omega)
  have he : (2*z+k)*(2*k)=k*(4*z)+2*(k*k) := by ring
  rw [he]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.side
#print axioms A211384Rounding.LastFall.FirstTilt.binary_side
