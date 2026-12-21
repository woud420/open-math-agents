import A211384Track22OrbitSkew

/-!
# Every admissible interval pays for the entire base jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_stride (h : Peak p q z) (hw : 1<w)
    (ho : ¬2∣s ∨ ¬2∣c) (hc : 0<c) (ht : 0<t) (hu : p*z≤s*w)
    (he : s*c≤(p-1)*t) (hy : 2*(p-1)*(t*w)≤q*z) :
    a z*a (c*w)<a w*a (t*w) := by
  have hz := h.base
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have h₁ := Nat.mul_pos (by omega : 0<p) (by omega : 0<z)
  have h₂ := h.before.orbit_skew hw hp (Nat.pos_of_mul_pos_right
    (by omega : 0<s*w)) ho hc ht he hy
    (Nat.mul_pos (by omega) (by omega)) (by rw [Nat.mul_assoc];exact Nat.le_refl _)
  have h₃ := Nat.mul_le_mul_left (a w) h₂
  rw [←Nat.mul_assoc,Nat.mul_comm (a w),quot,Nat.mul_left_comm (a w) (Q ..)] at h₃
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right _ (term_mono hu)) h₃
  rw [←quot p z,Nat.mul_assoc] at h₄
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h₄
    (Nat.mul_lt_mul_of_pos_right h.loss (Nat.mul_pos (positive (by omega)) (positive
      (Nat.mul_pos ht (by omega))))))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride
