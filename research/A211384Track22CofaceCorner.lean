import A211384Track22CofaceMerge

/-!
# A complementary formula for the denominator at a deletion pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceGap (p z i : Nat) := a (p*z)/a (p*i)

theorem face_gap_mul (p : Nat) (hi : i∣z) :
    faceGap p z i*a (p*i)=a (p*z) :=
  Nat.div_mul_cancel (divides (Nat.mul_dvd_mul_left p hi))

theorem face_gap_pos (hp : 0<p) (hz : 0<z) (hi : i∣z) : 0<faceGap p z i :=
  Nat.pos_of_mul_pos_right (show 0<faceGap p z i*a (p*i) by
    rw [face_gap_mul p hi];exact positive (Nat.mul_pos hp hz))

theorem face_corner_gap (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : i∣z) (hj : j∣z) :
    cornerRaw p q z i j=residual (requirement p q z) (faceGap p z i*faceGap q z j) := by
  have hx := positive (Nat.mul_pos hp (Nat.pos_of_dvd_of_pos hi hz))
  have hy := positive (Nat.mul_pos hq (Nat.pos_of_dvd_of_pos hj hz))
  rw [cornerRaw,←residual_scale (Nat.mul_pos hx hy)
    (Nat.mul_pos (face_gap_pos hp hz hi) (face_gap_pos hq hz hj)),Nat.mul_comm
    (a (p*i)*a (q*j)),Nat.mul_mul_mul_comm (faceGap p ..),face_gap_mul p hi,
    face_gap_mul q hj,residual_cancel (Nat.mul_pos (positive (Nat.mul_pos hp hz))
      (positive (Nat.mul_pos hq hz)))]
  rfl

end A211384Rounding
#print axioms A211384Rounding.face_gap_mul
#print axioms A211384Rounding.face_gap_pos
#print axioms A211384Rounding.face_corner_gap
