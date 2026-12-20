import A211384Track22FiniteCofaceCell

/-!
# Coprimality for two cells increasing in both coordinates
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_before_mono (hz : 0<z) (hl : i≤j) : faceBefore p z i∣faceBefore p z j := by
  unfold faceBefore faceOld
  apply Finset.lcm_dvd
  intro k hk
  obtain ⟨hh,hx⟩ := (face_mem hz).mp hk
  exact Finset.dvd_lcm (f:=cofaceFree p z) ((face_mem hz).mpr ⟨hh,Nat.lt_of_lt_of_le hx hl⟩)

theorem face_room_mono (hz : 0<z) (hc : 0<c) (hl : i≤x) (hr : j≤y) :
    faceRoom p q z c x y∣faceRoom p q z c i j :=
  corner_restrict hc hc (Nat.dvd_refl _)
    (Nat.mul_dvd_mul (face_before_mono hz hl) (face_before_mono hz hr))

theorem face_order (hp : 0<p) (hq : 0<q) (hz : 0<z) (hc : 0<c)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hl : i<x) (hr : j<y) :
    Nat.Coprime (faceCell p q z c i j) (faceCell p q z c x y) := by
  apply face_cross_separate (face_input_pos hp hi.1) (face_input_pos hq hj.1)
    (face_input_pos hp (Nat.lt_trans hi.1 hl))
  apply Nat.dvd_trans (face_room_mono hz hc (show i+1≤x from hl) (show j+1≤y from hr))
  rw [face_room_step hp hz hc hi]
  unfold faceRoom
  rw [←(face_prefix_mul (q:=1) hq Nat.zero_lt_one hz hj).1,
    Nat.mul_comm (faceInput q z j),←Nat.mul_assoc,
    residual_cancel hc (w:=faceBefore p z i*faceBefore q z j),
    ←residual_cancel (Nat.pos_of_dvd_of_pos (residual_dvd ..) hc),Nat.mul_comm (faceInput q z j)]

end A211384Rounding
#print axioms A211384Rounding.face_before_mono
#print axioms A211384Rounding.face_room_mono
#print axioms A211384Rounding.face_order
