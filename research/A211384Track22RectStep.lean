import A211384Track22RectRatio

/-!
# Interior endpoints at the first failed comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem FirstRect.left_step (h : FirstRect x y z w) (hl : 2*z<x) :
    a w*a (x-1)<a (w-3)*a x := by
  obtain ⟨hz,hx,hy,hu⟩ := h.corner.1
  have ht := h.corner.1.height
  have ha : (x-1)*y≤(w-3)*z := by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul]
    omega
  have hd := h.before _ _ _ _ ⟨hz,by omega,hy,ha⟩ (by omega)
  have hf : a w*a z<a x*a y := Nat.lt_of_not_ge h.fail
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [Nat.mul_right_comm (a w),Nat.mul_right_comm _ (a x)]
  refine Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hf (positive (by omega : 0<x-1))) ?_
  rw [Nat.mul_comm (a x),Nat.mul_right_comm, Nat.mul_comm (a y)]
  exact Nat.mul_le_mul_right _ hd

theorem FirstRect.right_step (h : FirstRect x y z w) (hl : 3*z<y) :
    a w*a (y-1)<a (w-2)*a y := by
  obtain ⟨hz,hx,hy,hu⟩ := h.corner.1
  have ht := h.corner.1.height
  have ha : x*(y-1)≤(w-2)*z := by
    rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_one]
    omega
  have hd := h.before _ _ _ _ ⟨hz,hx,by omega,ha⟩ (by omega)
  have hf : a w*a z<a x*a y := Nat.lt_of_not_ge h.fail
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [Nat.mul_right_comm (a w),Nat.mul_right_comm _ (a y)]
  refine Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hf (positive (by omega : 0<y-1))) ?_
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ hd

end A211384Rounding
#print axioms A211384Rounding.FirstRect.left_step
#print axioms A211384Rounding.FirstRect.right_step
