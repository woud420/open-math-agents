import A211384Track22CofaceCorner
import A211384Track22FiniteCofaceDiagonal

/-!
# The precise cost of deleting an exceptional factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceTrim (p z i : Nat) := Q p z/cofaceFree p z i

theorem face_trim_mul (hp : 0<p) (hz : 0<z) (hi : i∣z) :
    faceTrim p z i*cofaceFree p z i=Q p z :=
  Nat.div_mul_cancel (coface_free_dvd hp hz hi)

theorem face_trim_pos (hp : 0<p) (hz : 0<z) (hi : i∣z) :
    0<faceTrim p z i :=
  Nat.pos_of_mul_pos_right (show 0<faceTrim p z i*cofaceFree p z i by
    rw [face_trim_mul hp hz hi];exact q_pos hp hz)

theorem face_trim_eq (hp : 0<p) (hz : 0<z) (hi : i∣z) :
    faceTrim p z i=residual (Q p z) (cofaceFree p z i) := by
  rw [residual,Nat.gcd_eq_right (coface_free_dvd hp hz hi)]
  rfl

theorem face_trim_gap (hp : 0<p) (hz : 0<z) (hi : i∣z) :
    faceTrim p z i∣faceGap p z i := by
  rw [face_trim_eq hp hz hi]
  apply (residual_spec (q_pos hp hz)).mpr
  apply Nat.dvd_of_mul_dvd_mul_right (positive hz)
  rw [quot,Nat.mul_assoc,cofaceFree,rise_residual_lcm
    (positive (Nat.mul_pos hp (Nat.pos_of_dvd_of_pos hi hz)))]
  exact Nat.dvd_trans (show a (p*z)∣faceGap p z i*a (p*i) by rw [face_gap_mul p hi])
    (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left ..))

end A211384Rounding
#print axioms A211384Rounding.face_trim_mul
#print axioms A211384Rounding.face_trim_pos
#print axioms A211384Rounding.face_trim_eq
#print axioms A211384Rounding.face_trim_gap
