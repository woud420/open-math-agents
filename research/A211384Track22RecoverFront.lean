import A211384Track22RecoverInnerFirst
import A211384Track22ActualSmall

/-!
# Comparison at a larger base, including the first failed index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.beyond (h : FirstTilt n z x y) (hb : z < b)
    (hu : 2*b ≤ u) (hv : 3*b ≤ v) (ht : u*v < (n+1)*b) :
    a u * a v ≤ a n * a b :=
  Nat.le_of_not_gt fun hh => hb.not_ge (h.last _ _ _
    ⟨h.base.trans hb,hu,hv,ht,hh⟩)

theorem FirstTilt.binary_after (h : FirstTilt n z (2*z) y) (hb : z < b) (hy : 3*b ≤ y) :
    Q 2 b ≤ Q 2 y ∧ Q 2 y < Q 2 z := by
  obtain ⟨hn,hd,_⟩ := h.binary (by omega)
  have hz := h.base
  have hh := h.beyond hb le_rfl hy (by
    rw [hn,Nat.mul_right_comm 2 b y,Nat.add_mul,Nat.one_mul];omega)
  rw [hn,←quot 2 b,←quot 2 y,Nat.mul_right_comm (Q 2 b)] at hh
  exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hh (positive (by omega)))
    (positive (by omega)),hd⟩

theorem FirstTilt.ternary_after (h : FirstTilt n z x (3*z)) (hb : z < b) (hx : 2*b ≤ x) :
    Q 3 b ≤ Q 3 x ∧ Q 3 x < Q 3 z := by
  have hz := h.base
  have ht := h.tight
  rw [← Nat.mul_assoc,Nat.mul_comm x 3] at ht
  have := Nat.le_of_mul_le_mul_right ht (by omega)
  have hn : n = 3*x := by have := h.floor;omega
  have hh := h.beyond hb hx le_rfl (by
    rw [hn,←Nat.mul_assoc,Nat.mul_comm x 3,Nat.add_mul,Nat.one_mul];omega)
  have hd := h.loss
  rw [hn,←quot 3 x,←quot 3 b,Nat.mul_left_comm,←Nat.mul_assoc] at hh
  rw [hn,←quot 3 x,←quot 3 z,Nat.mul_left_comm (a x),←Nat.mul_assoc (Q 3 z)] at hd
  exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hh (positive (by omega)))
    (positive (by omega)),Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hd)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.beyond
#print axioms A211384Rounding.LastFall.FirstTilt.binary_after
#print axioms A211384Rounding.LastFall.FirstTilt.ternary_after
