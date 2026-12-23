import A211384Track22RecoverFirstSweepAny

/-!
# The exact scale-six endpoint and the earlier strict gains
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.six_iff (h : FirstTie n z x y) :
    n = 6*z ↔ x=2*z ∧ y=3*z := by
  have hf := h.floor
  have hz := h.after_two
  have hx := h.left
  have hy := h.right
  constructor
  · omega
  rintro ⟨rfl,rfl⟩
  have hh := h.tight
  rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc,show 2*3=6 by decide] at hh
  have := Nat.le_of_mul_le_mul_right hh (by omega)
  omega

theorem FirstTie.corner (h : FirstTie n z (2*z) (3*z)) :
    n=6*z ∧ Q 2 (3*z) ≤ Q 2 z ∧ Q 3 (2*z) ≤ Q 3 z := by
  have hn := h.six_iff.mpr ⟨rfl,rfl⟩
  have hz := h.after_two
  have ht := h.contact
  rw [hn] at ht
  have hh := ht
  rw [show 6*z=2*(3*z) by omega,←quot 2 (3*z),←quot 2 z,Nat.mul_right_comm (Q 2 (3*z))] at ht
  rw [show 6*z=3*(2*z) by omega,←quot 3 (2*z),←quot 3 z,Nat.mul_right_comm (Q 3 (2*z)),
    Nat.mul_comm (a (2*z))] at hh
  exact ⟨hn,Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right ht (positive (by omega)))
    (positive (by omega)),Nat.le_of_mul_le_mul_right
      (Nat.le_of_mul_le_mul_right hh (positive (by omega))) (positive (by omega))⟩

theorem FirstTie.before_six (h : FirstTie n z (2*z) (3*z))
    (hb : 2 < b) (hl : b < z) :
    Q 2 b < Q 2 (3*b) ∧ Q 3 b < Q 3 (2*b) ∧
    Q 2 b < Q 2 (3*z-1) ∧ Q 3 b < Q 3 (2*z-1) := by
  have := h.corner.1
  exact ⟨h.lower le_rfl hb le_rfl (by omega),h.lower_odd le_rfl hb le_rfl (by omega),
    h.lower le_rfl hb (by omega) (by omega),h.lower_odd le_rfl hb (by omega) (by omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.six_iff
#print axioms A211384Rounding.LastFall.FirstTie.corner
#print axioms A211384Rounding.LastFall.FirstTie.before_six
