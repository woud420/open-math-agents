import A211384Track22RecoverFrontShift

/-!
# A long right interval forces two exceptional doubling comparisons
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.narrow_left (h : FirstTilt n z x y) (hy : 4*z ≤ y) :
    x < 3*z := by
  by_contra! hx
  exact hy.not_gt (h.swap hx).small.1

theorem FirstTilt.double_left (h : FirstTilt n z x y) (hy : 6*z ≤ y) :
    Q 2 x < Q 2 z := by
  have hz := h.base
  have hh := h.future_left (by omega : z < 2*z) (by omega)
    (Nat.mul_le_mul_left 2 h.left) (le_of_eq (by ac_rfl))
  rw [←quot 2 x,←quot 2 z,Nat.mul_left_comm (a x),←Nat.mul_assoc (Q 2 z)] at hh
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hh)

theorem FirstTilt.double_box (h : FirstTilt n z (2*z) y) (hy : 6*z ≤ y) :
    Q 2 (2*z) ≤ Q 2 y ∧ Q 2 y < Q 2 z ∧
    (∀ b, z < b → b ≤ 2*z → Q 2 b < Q 2 z) ∧
    (∀ t, 3*z ≤ t → t < y → Q 2 z ≤ Q 2 t) := by
  have hz := h.base
  obtain ⟨_,hd,_,hb,ht⟩ := h.binary_span (by omega)
  exact ⟨hb _ (by omega) (by omega),hd,fun b hu hl => (hb b hu (by omega)).trans_lt hd,ht⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.narrow_left
#print axioms A211384Rounding.LastFall.FirstTilt.double_left
#print axioms A211384Rounding.LastFall.FirstTilt.double_box
