import A211384Track22FaceExchange

/-!
# If the first increase is an equality then all three are
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem Peak.face_prior (h : Peak p q z) (hx : 1<x) (hl : x<z) :
    value p q x ≤ a (p*q*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hh := h.before p q x h.pair hx
    (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos (by omega) (by omega)))
  rw [value,Nat.mul_assoc,←quot p (q*x)]
  exact Nat.mul_le_mul_right _ hh

theorem face_flat {A B C D : Nat} (ha : 0<A) (hb : 0<B) (hac : A≤C) (hbd : B≤D)
    (he : C*D≤A*B) : A=C ∧ B=D := by
  exact ⟨Nat.le_antisymm hac (Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left _ hbd) he) hb),
    Nat.le_antisymm hbd (Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.mul_le_mul_right _ hac) he) ha)⟩

theorem FaceCase.flat (k : FaceCase p q r s x) (h : Peak p q (r*(s*x)))
    (he : a (p*q*x)=value p q x) :
    a (p*q*(r*x))=value p q (r*x) ∧ a (p*q*(s*x))=value p q (s*x) ∧
      Peak r s (p*q*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hx := k.positive
  have hv (i) (hi : 0<i) : 0<value p q i :=
    Nat.mul_pos (q_pos (by omega) hi) (A211384Rounding.positive (Nat.mul_pos (by omega) hi))
  have hr := lt_index k.left.large (by omega : 0<x)
  have hs := lt_index k.right.large (by omega : 0<x)
  have hl := h.face_prior (by omega : 1<r*x) (by rw [Nat.mul_left_comm];exact lt_index k.right.large (by omega))
  have hh := h.face_prior (by omega : 1<s*x) (lt_index k.left.large (by omega))
  have hc := k.bound
  rw [Concentrated,he] at hc
  obtain ⟨h₁,h₂⟩ := face_flat (hv _ (by omega)) (hv _ (by omega)) hl hh
    (Nat.le_of_mul_le_mul_left hc (hv _ (by omega)))
  exact ⟨h₁.symm,h₂.symm,k.exchange h (by rw [he,h₁,h₂];exact Nat.le_refl _)⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.face_prior
#print axioms A211384Rounding.face_flat
#print axioms A211384Rounding.FaceCase.flat
