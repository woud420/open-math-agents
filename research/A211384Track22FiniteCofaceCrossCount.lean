import A211384Track22FiniteCofaceMatch

/-!
# A block of paired depths contributes its entire power to the exact product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_cross_count (hu : 0<u) (hv : 0<v) (hc : 0<c) (ht : IsPrime t) (hm : 0<m) :
    t^m∣faceCross u v c ↔
      m≤u.factorization t ∧ m≤v.factorization t ∧
      m≤c.factorization t ∧ c.factorization t+m≤u.factorization t+v.factorization t := by
  have hh := Nat.pos_of_dvd_of_pos (residual_dvd c v) hc
  have ha := Nat.pos_of_dvd_of_pos (residual_dvd u (residual c v)) hu
  have hb := Nat.pos_of_dvd_of_pos (residual_dvd u c) hu
  have hd : 0<faceCross u v c := Nat.pos_of_dvd_of_pos (residual_dvd ..) ha
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization hd.ne',faceCross,
    joint_value_residual ha hb,joint_value_residual hu hh,joint_value_residual hu hc,
    joint_value_residual hc hv]
  omega

theorem FaceMark.bracket (h : FaceMark p z t n i)
    (hp : 0<p) (hz : 0<z) (ht : IsPrime t) (hn : n<(Q p z).factorization t) :
    (faceBefore p z i).factorization t+n<(Q p z).factorization t ∧
    (Q p z).factorization t≤(faceBefore p z i).factorization t+
      (faceInput p z i).factorization t+n := by
  have h₁ := h.before hp hz ht hn
  have h₂ := h.2.1
  have hv := joint_value_residual (coface_free_pos (z:=z) hp h.1.1)
    (face_before_pos (n:=i) hp hz) t
  rw [face_trim_eq hp hz h.1.2.2,joint_value_residual (q_pos hp hz)
    (coface_free_pos hp h.1.1)] at h₂
  unfold faceInput
  omega

end A211384Rounding
#print axioms A211384Rounding.face_cross_count
#print axioms A211384Rounding.FaceMark.bracket
