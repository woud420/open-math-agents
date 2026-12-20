import A211384Track22CofaceIncrement
import A211384Track22OriginCorner

/-!
# Splitting an increase across two ordered divisor lists
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceCross (u v c : Nat) :=
  residual (residual u (residual c v)) (residual u c)

theorem face_cross_mul (hu : 0<u) :
    faceCross u v c * residual u c = residual u (residual c v) := by
  rw [faceCross,rise_residual_lcm (Nat.pos_of_dvd_of_pos (residual_dvd ..) hu)]
  exact Nat.dvd_antisymm (Nat.lcm_dvd (Nat.dvd_refl _)
    (corner_restrict hu hu (Nat.dvd_refl _) (residual_dvd ..))) (Nat.dvd_lcm_left ..)

theorem face_cross_bal (hu : 0<u) (hv : 0<v) :
    faceCross u v c * (residual u c*residual v c) = residual (u*v) c := by
  rw [←Nat.mul_assoc,face_cross_mul hu,Nat.mul_comm,coface_factor hv hu]

theorem face_cross_symm (hu : 0<u) (hv : 0<v) :
    faceCross u v c=faceCross v u c := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd u c) hu)
    (Nat.pos_of_dvd_of_pos (residual_dvd v c) hv))
  rw [face_cross_bal hu hv,Nat.mul_comm u v,Nat.mul_comm (residual u c),
    face_cross_bal hv hu]

end A211384Rounding
#print axioms A211384Rounding.face_cross_mul
#print axioms A211384Rounding.face_cross_bal
#print axioms A211384Rounding.face_cross_symm
