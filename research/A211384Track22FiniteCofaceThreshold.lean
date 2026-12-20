import A211384Track22FiniteCofaceTrim

/-!
# The exceptional factors determine every earlier joint contribution exactly
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_limit_pair (hp : 1<p) (hq : 1<q) (hz : 0<z) (b : Nat) :
    residual (Q p z*Q q z) (faceLimit p q z b)=residual (requirement p q z) b := by
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt hq
  rw [faceLimit,residual_scale (q_pos hp' hz) (q_pos hq' hz),
    need_eq hp hq' hz,residual_cancel (q_pos hp' hz)]

theorem face_trim_exact (hp : 1<p) (hq : 1<q) (hz : 0<z) (hb : 0<b)
    (hi : i∣z) (hj : j∣z) :
    residual (cornerRaw p q z i j) b=residual (residual (requirement p q z) b)
      (faceTrim p z i*faceTrim q z j) := by
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt hq
  have hs : 0<requirement p q z := by
    rw [need_eq hp hq' hz]
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp' hz)
  apply Nat.dvd_antisymm
  · rw [face_corner_gap hp' hq' hz hi hj,←residual_cancel hs,←residual_cancel hs,
      Nat.mul_comm _ b]
    exact corner_restrict hs hs (Nat.dvd_refl _) (Nat.mul_dvd_mul_left _
      (Nat.mul_dvd_mul (face_trim_gap hp' hz hi) (face_trim_gap hq' hz hj)))
  rw [←face_limit_pair hp hq hz b,←residual_cancel (Nat.mul_pos (q_pos hp' hz) (q_pos hq' hz)),
    ←face_trim_mul hp' hz hi,←face_trim_mul hq' hz hj,Nat.mul_mul_mul_comm (faceTrim p ..),
    Nat.mul_comm (faceTrim p ..*_),residual_scale
      (Nat.mul_pos (coface_free_pos hp' (Nat.pos_of_dvd_of_pos hi hz))
        (coface_free_pos hq' (Nat.pos_of_dvd_of_pos hj hz)))
      (Nat.mul_pos (face_trim_pos hp' hz hi) (face_trim_pos hq' hz hj))]
  exact face_limit_raw hp hq hz hb hi hj

end A211384Rounding
#print axioms A211384Rounding.face_limit_pair
#print axioms A211384Rounding.face_trim_exact
