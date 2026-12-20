import A211384Track22CofaceException
import A211384Track22OriginCornerRiseShare

/-!
# A divisor step after removing the final modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_increment_eq (hu : 0<u) (hx : 0<x) (hy : 0<y) :
    residual (residual u x) (residual y x) =
      residual u (y*residual x y) := by
  rw [←residual_cancel hu,Nat.mul_comm x, rise_residual_lcm hy,
    Nat.mul_comm y, rise_residual_lcm hx,Nat.lcm_comm]

theorem face_increment_mul (hu : 0<u) (hx : 0<x) (hy : 0<y) :
    residual u (y*residual x y)*residual x y=residual (Nat.lcm u x) y := by
  rw [←face_increment_eq hu hx hy,Nat.mul_comm,←coface_factor hx
    (Nat.pos_of_dvd_of_pos (residual_dvd u x) hu),rise_residual_lcm hu]

end A211384Rounding
#print axioms A211384Rounding.face_increment_eq
#print axioms A211384Rounding.face_increment_mul
