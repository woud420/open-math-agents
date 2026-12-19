import A211384Track22FaceCase

/-!
# When the two compared pairs exchange places
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem Peak.alternate (h : Peak p q z) (hr : Pair r s) (hx : 1<x)
    (he : r*s*x=p*q*z) (hv : value p q z≤value r s x) : Peak r s x := by
  have hq := h.pair.right.large
  have ht := hr.right.large
  have hz := h.base
  refine ⟨hr,hx,he.symm ▸ h.before,?_,?_⟩
  · apply (value_top (by omega) (by omega)).mpr
    rw [he]
    exact Nat.lt_of_lt_of_le ((value_top (by omega) (by omega)).mp h.loss) hv
  exact fun i j d hi hd he' => Nat.le_trans (h.best i j d hi hd (he'.trans he)) hv

theorem FaceCase.exchange (k : FaceCase p q r s x) (h : Peak p q (r*(s*x)))
    (he : a (p*q*x)*(value p q (r*x)*value p q (s*x)) ≤
      value p q x*(a (p*q*(r*x))*a (p*q*(s*x)))) : Peak r s (p*q*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hi := k.lt
  have hx := k.positive
  have hh := Nat.mul_pos (by omega : 0<p) (by omega : 0<q)
  apply h.alternate ⟨k.left,k.right,by omega⟩
    (Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left _ hh)) (by ac_rfl)
  rw [←face_cross,←k.cancels,Nat.mul_comm (value p q (r*(s*x))),
    Nat.mul_left_comm (a (p*q*x)),Nat.mul_comm (a (p*q*x))] at he
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left he
    (Nat.mul_pos (q_pos (by omega) (by omega)) (A211384Rounding.positive (Nat.mul_pos (by omega) (by omega)))))
    (A211384Rounding.positive (Nat.mul_pos hh (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.alternate
#print axioms A211384Rounding.FaceCase.exchange
