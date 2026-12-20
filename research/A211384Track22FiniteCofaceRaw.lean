import A211384Track22CofaceRaw
import A211384Track22FiniteCofaceProduct

/-!
# Each cell divides the actual denominator at every common earlier multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_cell_raw (hp : 1<p) (hq : 0<q) (hz : 0<z) (hb : 0<b)
    (hi : 0< i) (hj : 0<j) :
    faceCell p q z (faceLimit p q z b) i j∣residual (cornerRaw p q z i j) b := by
  have hp' := Nat.zero_lt_of_lt hp
  have hu := positive (Nat.mul_pos hp' hi)
  have hv := positive (Nat.mul_pos hq hj)
  have h₁ := face_limit_pos hp hq hz hb
  rw [faceCell,faceRoom,faceInput,faceInput,cofaceFree,cofaceFree,
    ←residual_cancel hu,←residual_cancel hv,Nat.mul_comm (a z) (faceBefore p ..),
    Nat.mul_comm (a z) (faceBefore q ..),←residual_scale h₁ (Nat.mul_pos (positive hz) (positive hz)),
    Nat.mul_mul_mul_comm (faceBefore p ..),cornerRaw,←residual_cancel (Nat.mul_pos hu hv)]
  have he : faceLimit p q z b*(a z*a z)=a z*modulus (p*q*z)*b := by
    rw [Nat.mul_left_comm,face_limit_mul hp hq hz,←Nat.mul_assoc]
  rw [he]
  exact face_cross_raw hu hv (Nat.mul_pos (Nat.mul_pos (positive hz) (modulus_pos _)) hb)

theorem face_cell_charge (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    faceCell p q z c i j∣Nat.gcd (multiplier (p*i)) (multiplier (q*j)) := by
  apply Nat.dvd_gcd
  · exact Nat.dvd_trans (face_cross_left ..) (face_input_charge hp hz hi)
  rw [face_cell_symm (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hi.1 hj.1]
  exact Nat.dvd_trans (face_cross_left ..) (face_input_charge hq hz hj)

end A211384Rounding
#print axioms A211384Rounding.face_cell_raw
#print axioms A211384Rounding.face_cell_charge
