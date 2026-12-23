import A211384Track22RecoverGridSlope

/-!
# Paying the lost quotient levels as well as the final jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.binary_slack (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hv : 3*z ≤ y-t) (hu : (2*z+k)*(y-t) < n*z) :
    (a (2*z+k)-a (2*z))*a (y-t) +
      ((a n-a (n-1))+dropAt z y*a y)*a z ≤ a (2*z)*(a y-a (y-t)) := by
  obtain ⟨hn,hd,_⟩ := h.binary hy
  have hz := h.base
  have hs := h.previous hz (by omega : 2*z ≤ 2*z+k) hv (by omega : n-1 < n)
    (by rwa [Nat.sub_add_cancel (by omega)])
  have hm := Nat.mul_le_mul_right (a (y-t)) (term_mono (by omega : 2*z ≤ 2*z+k))
  have hp := Nat.mul_le_mul_right (a z) (term_mono (Nat.sub_le n 1))
  have hf : a n*a z + dropAt z y*a y*a z = a (2*z)*a y := by
    rw [hn,←quot 2 y,←quot 2 z,←Nat.add_mul,←Nat.add_mul,dropAt,
      Nat.add_sub_of_le hd.le,Nat.mul_right_comm (Q 2 z)]
  rw [Nat.add_mul,Nat.sub_mul,Nat.sub_mul,Nat.mul_sub]
  omega

theorem FirstTilt.window_charge (h : FirstTilt n z (2*z) y)
    (hk : 0 < k) (hy : 3*z+2*k ≤ y) (hl : y ≤ 4*z) :
    (a (2*z+k)-a (2*z))*a (y-2*k) +
      ((a n-a (n-1))+dropAt z y*a y)*a z ≤ a (2*z)*(a y-a (y-2*k)) := by
  have hn := (h.binary (by omega)).1
  refine h.binary_slack (by omega) (by omega) ?_
  rw [hn,Nat.mul_sub,Nat.add_mul,Nat.mul_right_comm 2 z y]
  have hh := Nat.mul_le_mul_left k hl
  have hd := Nat.mul_pos hk hk
  have hz := h.base
  have hh' := Nat.mul_pos (show 0 < 2*y by omega) (show 0 < z by omega)
  have he : (2*z+k)*(2*k)=k*(4*z)+2*(k*k) := by ring
  rw [he]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.binary_slack
#print axioms A211384Rounding.LastFall.FirstTilt.window_charge
