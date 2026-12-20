import A211384Track22FiniteCofaceRow

/-!
# Divisor pairs factor the uncancelled denominator exactly
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceLimit (p q z b : Nat) := K p (q*z)*b*Q q z

theorem face_limit_mul (hp : 1<p) (hq : 0<q) (hz : 0<z) :
    faceLimit p q z b*a z=modulus (p*q*z)*b := by
  rw [faceLimit,Nat.mul_assoc,quot,Nat.mul_right_comm,pitch hp (Nat.mul_pos hq hz),
    Nat.mul_assoc p]

theorem face_limit_symm (hp : 1<p) (hq : 1<q) (hz : 0<z) :
    faceLimit p q z b=faceLimit q p z b := by
  apply Nat.eq_of_mul_eq_mul_right (positive hz)
  rw [face_limit_mul hp (by omega) hz,face_limit_mul hq (by omega) hz,Nat.mul_comm p q]

theorem face_limit_pos (hp : 1<p) (hq : 0<q) (hz : 0<z) (hb : 0<b) :
    0<faceLimit p q z b :=
  Nat.mul_pos (Nat.mul_pos (pitch_pos hp (Nat.mul_pos hq hz)) hb) (q_pos hq hz)

theorem face_prefix_last (hz : 0<z) : facePrefix z z=z.properDivisors := by
  ext i
  rw [face_mem hz,corner_row_iff hz]
  exact ⟨And.left,fun hi=>⟨hi,hi.2.1⟩⟩

theorem face_cell_row (hp : 1<p) (hq : IsPrime q) (hz : 1<z) (hb : 0<b)
    (he : a z=modulus z) (ha : a (q*z)=modulus (q*z)) (hi : CornerIndex z i) :
    (∏ j∈z.properDivisors, faceCell p q z (faceLimit p q z b) i j) =
      facePiece p z (K p (q*z)*b) i := by
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have hd : Q p z∣faceLimit p q z b := by
    rw [face_limit_symm hp hq.large hz',faceLimit]
    exact Nat.dvd_mul_left ..
  have hk := Nat.mul_pos (pitch_pos hp (Nat.mul_pos hq' hz')) hb
  rw [←face_prefix_last hz',face_row_prod hp' hq' hz' (face_limit_pos hp hq' hz' hb) hi hd,
    faceRow,faceRoom,face_before_last hq hz he ha,faceLimit,residual_scale hk (q_pos hq' hz'),
    face_piece_eq hp' hz' hk hi.1]

end A211384Rounding
#print axioms A211384Rounding.face_limit_mul
#print axioms A211384Rounding.face_limit_symm
#print axioms A211384Rounding.face_limit_pos
#print axioms A211384Rounding.face_prefix_last
#print axioms A211384Rounding.face_cell_row
