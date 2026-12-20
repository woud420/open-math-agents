import A211384Track22FiniteCofaceRectangle

/-!
# Exact denominator for the two opposite sides of a rectangle
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_limit_left (hp : 1<p) (hq : 1<q) (hz : 0<z) (hx : x∣z) :
    cofaceFree p z x∣faceLimit p q z b := by
  rw [face_limit_symm hp hq hz,faceLimit]
  exact Nat.dvd_trans (coface_free_dvd (Nat.zero_lt_of_lt hp) hz hx) (Nat.dvd_mul_left ..)

theorem face_limit_raw (hp : 1<p) (hq : 1<q) (hz : 0<z) (hb : 0<b)
    (hx : x∣z) (hy : y∣z) :
    residual (cofaceFree p z x*cofaceFree q z y) (faceLimit p q z b) ∣
      residual (cornerRaw p q z x y) b := by
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt hq
  have hx' := Nat.pos_of_dvd_of_pos hx hz
  have hy' := Nat.pos_of_dvd_of_pos hy hz
  have hu := positive (Nat.mul_pos hp' hx')
  have hv := positive (Nat.mul_pos hq' hy')
  have hd : cofaceFree q z y∣faceLimit p q z b :=
    Nat.dvd_trans (coface_free_dvd hq' hz hy) (Nat.dvd_mul_left ..)
  rw [←face_cross_bal (coface_free_pos hp' hx') (coface_free_pos hq' hy'),
    rise_unit (coface_free_pos hp' hx') (face_limit_left hp hq hz hx),
    rise_unit (coface_free_pos hq' hy') hd,Nat.mul_one,cornerRaw,
    ←residual_cancel (Nat.mul_pos hu hv)]
  have he : faceLimit p q z b*(a z*a z)=a z*modulus (p*q*z)*b := by
    rw [Nat.mul_left_comm,face_limit_mul hp hq' hz,←Nat.mul_assoc]
  have h₁ : residual (faceLimit p q z b*(a z*a z)) (a z*a z)=faceLimit p q z b := by
    rw [residual,Nat.gcd_eq_right (Nat.dvd_mul_left ..),Nat.mul_div_cancel _
      (Nat.mul_pos (positive hz) (positive hz))]
  rw [he] at h₁
  rw [←h₁]
  exact face_cross_raw hu hv (Nat.mul_pos (Nat.mul_pos (positive hz) (modulus_pos _)) hb)

end A211384Rounding
#print axioms A211384Rounding.face_limit_left
#print axioms A211384Rounding.face_limit_raw
