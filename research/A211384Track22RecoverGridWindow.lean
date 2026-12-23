import A211384Track22RecoverGridSlack

/-!
# An unweighted comparison of the two growth intervals at the binary boundary
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.window_strict (h : FirstTilt n z (2*z) y)
    (hk : 0 < k) (hy : 3*z+2*k ≤ y) (hl : y ≤ 4*z) :
    a (2*z+k)-a (2*z) + dropAt z y*a z < a y-a (y-2*k) := by
  have hh := h.window_charge hk hy hl
  have hz := h.base
  have hn := h.floor
  have h₁ := Nat.mul_le_mul_left (a (2*z+k)-a (2*z))
    (term_mono (show 2*z ≤ y-2*k by omega))
  have h₂ := Nat.mul_le_mul_right (a z) (Nat.mul_le_mul_left (dropAt z y)
    (term_mono (show 2*z ≤ y by omega)))
  have h₃ := Nat.mul_pos
    (Nat.sub_pos_of_lt (PowerLoss.strict_index (by omega : n-1 < n)))
    (positive (by omega : 0 < z))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (2*z))
  rw [Nat.add_mul,Nat.mul_right_comm (dropAt z y),Nat.mul_comm (a y-a (y-2*k))]
  rw [Nat.add_mul] at hh
  omega

theorem FirstTilt.window_step (h : FirstTilt n z (2*z) y)
    (hy : 3*z+2 ≤ y) (hl : y ≤ 4*z) :
    a (2*z+1)-a (2*z) + dropAt z y*a z < modulus y + modulus (y-1) := by
  have hh := h.window_strict (by decide : 0 < 1) hy hl
  have hz := h.base
  have ha := step_le (by omega : 3 ≤ y)
  have hb := step_le (by omega : 3 ≤ y-1)
  rw [Nat.sub_sub,show 1+1=2*1 by decide] at hb
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.window_strict
#print axioms A211384Rounding.LastFall.FirstTilt.window_step
