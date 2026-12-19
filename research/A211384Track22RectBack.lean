import A211384Track22RectStep

/-!
# Moving one row down with six places to spare
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def back (x z : Nat) := max (2*(z-1)) (x-4)

theorem FirstRect.shorter (h : FirstRect x y z w) (hl : 3≤z) :
    Corner (back x z) (y-3) (z-1) (w-6) := by
  obtain ⟨hc,_,hx,_,_⟩ := h.corner
  obtain ⟨hz,hu,hv,hm⟩ := hc
  have hh := h.corner.1.height
  have hw : w≤4*y := by
    have ha := Nat.mul_le_mul_right y (Nat.le_of_lt hx)
    rw [Nat.mul_right_comm 4 z] at ha
    have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h.tight ha)
    omega
  refine ⟨by omega, Nat.le_max_left ..,by omega,?_⟩
  unfold back
  by_cases hs : x-4≤2*(z-1)
  · rw [Nat.max_eq_left hs,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.max_eq_right (by omega : 2*(z-1)≤x-4),Nat.mul_sub,Nat.sub_mul,
    Nat.sub_mul,Nat.mul_sub,Nat.mul_one,Nat.sub_mul w 6 z]
  omega

theorem FirstRect.previous (h : FirstRect x y z w) (hl : 3≤z) :
    a (back x z)*a (y-3)≤a (w-6)*a (z-1) :=
  h.before _ _ _ _ (h.shorter hl) (by have := h.corner.1.height;omega)

theorem FirstRect.width (h : FirstRect x y z w) (hl : 3≤z)
    (he : a (w-6)+b≤a w) :
    (a (back x z)*a (y-3)+b*a (z-1))*a z<a x*a y*a (z-1) := by
  have hh := Nat.add_le_add_right (h.previous hl) (b*a (z-1))
  rw [←Nat.add_mul] at hh
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.le_trans hh (Nat.mul_le_mul_right _ he))) ?_
  rw [Nat.mul_right_comm (a w)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge h.fail)
    (positive (by omega : 0<z-1))

end A211384Rounding
#print axioms A211384Rounding.FirstRect.shorter
#print axioms A211384Rounding.FirstRect.previous
#print axioms A211384Rounding.FirstRect.width
