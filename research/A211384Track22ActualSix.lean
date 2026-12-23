import A211384Track22ActualFinal

/-!
# The two predecessor rows at a first decrease on scale six
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.six_eq (h : FirstTilt n z (2*z) (3*z)) : n = 6*z := by
  have ht := h.tight
  have hz := h.base
  rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc] at ht
  have := Nat.le_of_mul_le_mul_right ht (by omega)
  have := h.floor
  omega

theorem FirstTilt.six_loss (h : FirstTilt n z (2*z) (3*z)) :
    Q 2 (3*z) < Q 2 z ∧ Q 3 (2*z) < Q 3 z := by
  have hz := h.base
  have hh := h.loss
  have hl := h.loss
  rw [show n=2*(3*z) by have := h.six_eq;omega,←quot 2 (3*z),←quot 2 z,
    Nat.mul_right_comm (Q 2 (3*z))] at hh
  rw [show n=3*(2*z) by have := h.six_eq;omega,←quot 3 (2*z),←quot 3 z,
    Nat.mul_comm (a (2*z)) (Q 3 z*a z),Nat.mul_right_comm (Q 3 (2*z))] at hl
  exact ⟨Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hh),
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hl)⟩

theorem FirstTilt.six_before (h : FirstTilt n z (2*z) (3*z)) (hb : 1 < b) (hl : b < z) :
    Q 2 b ≤ Q 2 (3*z-2) ∧ Q 2 b ≤ Q 2 (3*z-1) ∧ Q 3 b ≤ Q 3 (2*z-1) := by
  have := h.six_eq
  exact ⟨h.binary_pre hb (by omega) (by omega),h.binary_pre hb (by omega) (by omega),
    h.ternary_pre hb (by omega) (by omega)⟩

theorem FirstTilt.six_width (h : FirstTilt n z (2*z) (3*z)) (hb : 1 < b) (hl : b < z) :
    Q 2 b * a (3*z-1) + a 2 ≤ Q 2 (3*z) * a (3*z) ∧
    Q 3 b * a (2*z-1) + a 3 ≤ Q 3 (2*z) * a (2*z) := by
  obtain ⟨_,hu,hv⟩ := h.six_before hb hl
  exact ⟨cost (by decide) (by omega) hu le_rfl,cost (by decide) (by omega) hv le_rfl⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_eq
#print axioms A211384Rounding.LastFall.FirstTilt.six_loss
#print axioms A211384Rounding.LastFall.FirstTilt.six_before
#print axioms A211384Rounding.LastFall.FirstTilt.six_width
