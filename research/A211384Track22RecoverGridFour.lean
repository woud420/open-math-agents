import A211384Track22RecoverGridBack

/-!
# A factor of four for every backwards window
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.four_back (h : FirstTilt n z (2*z) y)
    (hy : 3*z < y) (hl : y < 4*z) (hk : 0 < k) (hb : k+1 < z) :
    Q 2 z*(a z-a (z-k)) + dropAt z y*a (z-k) <
      a y-a (max (3*(z-k)) (y-4*k)) := by
  refine h.backward hy (by omega) (by omega) (le_max_left ..) ?_
  rcases max_choice (3*(z-k)) (y-4*k) with he|he
  · rw [he,Nat.mul_left_comm z 3,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hy (by omega)
  rw [he,Nat.mul_sub,Nat.mul_sub y z, Nat.mul_comm z y,
    show z*(4*k)=4*z*k by ring]
  have hs := Nat.mul_lt_mul_of_pos_right hl hk
  have hh := Nat.mul_lt_mul_of_pos_left (by omega : k < z) (by omega : 0 < y)
  omega

theorem FirstTilt.back_interval (h : FirstTilt n z (2*z) y)
    (hy : 3*z < y) (hl : y < 4*z) (hk : 0 < k) (hb : k+1 < z)
    (hw : 4*k ≤ y-2) :
    Q 2 z*(a z-a (z-k)) + dropAt z y*a (z-k) <
      accumulated modulus (y-4*k) (4*k) := by
  have hh := h.four_back hy hl hk hb
  have ha := prefix_greedy (by omega : 2 ≤ y-4*k) (4*k)
  rw [Nat.sub_add_cancel (by omega)] at ha
  have := term_mono (le_max_right (3*(z-k)) (y-4*k))
  omega

theorem FirstTilt.back_force (h : FirstTilt n z (2*z) y)
    (hy : 3*z < y) (hl : y < 4*z) (hk : 0 < k) (hb : k+1 < z) (hw : 4*k ≤ y-2)
    (he : accumulated modulus (y-4*k) (4*k) ≤
      Q 2 z*accumulated (fee n) (z-k) k + dropAt z y*a (z-k)) :
    Earlier n := by
  by_contra hc
  have hh := h.back_interval hy hl hk hb hw
  have hv := prefix_fee hc (z-k) k
  rw [Nat.sub_add_cancel (by omega)] at hv
  have := Nat.mul_le_mul_left (Q 2 z) (by omega : accumulated (fee n) (z-k) k ≤ a z-a (z-k))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.four_back
#print axioms A211384Rounding.LastFall.FirstTilt.back_interval
#print axioms A211384Rounding.LastFall.FirstTilt.back_force
