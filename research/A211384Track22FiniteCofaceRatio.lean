import A211384Track22FiniteCofaceCharge

/-!
# An integer quotient at every intermediate divisor set
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceBase (p z n : Nat) := faceBefore p z n*a z
def faceTop (p q z n : Nat) := faceAfter p q z n*a (q*z)
def faceRatio (p q z n : Nat) := faceTop p q z n/faceBase p z n

theorem face_base_pos (hp : 0<p) (hz : 0<z) : 0<faceBase p z n := by
  have hh : faceBefore p z n∣Q p z :=
    (face_before_spec hp hz).mpr (by
      intro j hj _
      rw [quot]
      exact divides (Nat.mul_dvd_mul_left _ hj.2.2))
  exact Nat.mul_pos (Nat.pos_of_dvd_of_pos hh (q_pos hp hz)) (positive hz)

theorem face_top_pos (hp : 1<p) (hq : 0<q) (hz : 0<z) : 0<faceTop p q z n := by
  have hh : faceAfter p q z n∣K p (q*z) :=
    (face_after_spec (Nat.zero_lt_of_lt hp) hq hz).mpr (by
      intro j hj _
      exact (coface_ask_spec hq (Nat.zero_lt_of_lt hp) hz hj.1 hj.2.2).mp
        (coface_ask_dvd hq hp hz hj.1 hj.2.1 hj.2.2))
  exact Nat.mul_pos (Nat.pos_of_dvd_of_pos hh (pitch_pos hp (Nat.mul_pos hq hz)))
    (positive (Nat.mul_pos hq hz))

theorem face_ratio_mul (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    faceRatio p q z n*faceBase p z n=faceTop p q z n := by
  apply Nat.div_mul_cancel
  unfold faceTop faceBase
  rw [←quot q z,←Nat.mul_assoc]
  apply Nat.mul_dvd_mul_right
  apply (face_before_spec hp hz).mpr
  intro j hj hl
  rw [Nat.mul_assoc,quot]
  exact Nat.dvd_trans (divides (show p*j∣q*p*j by
    rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..))
    ((face_after_spec hp hq hz).mp (Nat.dvd_refl _) _ hj hl)

theorem face_ratio_pos (hp : 1<p) (hq : 0<q) (hz : 0<z) :
    0<faceRatio p q z n :=
  Nat.pos_of_dvd_of_pos ⟨_,(face_ratio_mul (n:=n) (Nat.zero_lt_of_lt hp) hq hz).symm⟩
    (face_top_pos hp hq hz)

end A211384Rounding
#print axioms A211384Rounding.face_base_pos
#print axioms A211384Rounding.face_top_pos
#print axioms A211384Rounding.face_ratio_mul
#print axioms A211384Rounding.face_ratio_pos
