import A211384Track22FiniteCofaceCrossCount

/-!
# Exact payment for consecutive opposite levels at a single pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_block (hp : 1<p) (hq : 1<q) (hz : 0<z) (hb : 0<b)
    (ht : IsPrime t) (hm : 0<m)
    (he : n+k+m=(residual (requirement p q z) b).factorization t)
    (h₁ : FaceMark p z t n i) (h₂ : FaceMark p z t (n+m-1) i)
    (h₃ : FaceMark q z t k j) (h₄ : FaceMark q z t (k+m-1) j) :
    t^m∣faceCell p q z (faceLimit p q z b) i j := by
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt hq
  have hl := face_debt_left hp hq' hz b t
  have hr := face_debt_left hq hp' hz b t
  rw [need_symm q p] at hr
  have h₁' := h₁.bracket hp' hz ht (by omega)
  have h₂' := h₂.bracket hp' hz ht (by omega)
  have h₃' := h₃.bracket hq' hz ht (by omega)
  have h₄' := h₄.bracket hq' hz ht (by omega)
  have hu := q_pos hp' hz
  have hv := q_pos hq' hz
  have hc := face_limit_pos hp hq' hz hb
  have hx := face_before_pos (n:=i) hp' hz
  have hy := face_before_pos (n:=j) hq' hz
  rw [←face_limit_pair hp hq hz b,joint_value_residual (Nat.mul_pos hu hv) hc,
    joint_value_mul hu hv] at he
  apply (face_cross_count (face_input_pos hp' h₁.1.1) (face_input_pos hq' h₃.1.1)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hc) ht hm).mpr
  rw [joint_value_residual hc (Nat.mul_pos hx hy),joint_value_mul hx hy]
  omega

end A211384Rounding
#print axioms A211384Rounding.face_block
