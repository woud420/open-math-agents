import A211384Track22FiniteCofaceRestrict

/-!
# Selected row contributions divide the corresponding reduced bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_piece_restrict (hp : 0<p) (hz : 0<z) (hk : 0<k) (hu : 0<u)
    (s : Finset Nat) (hs : ∀ i∈s, CornerIndex z i → cofaceFree p z i∣u) (n : Nat) :
    (∏ i∈faceSelected z n s, facePiece p z k i)∣residual u k := by
  induction n with
  | zero => simp [faceSelected,face_empty]
  | succ i ih =>
    by_cases hh : CornerIndex z i ∧ i∈s
    · obtain ⟨hi,hm⟩ := hh
      rw [face_selected_step hz hi hm,Finset.prod_insert (face_selected_before hz)]
      have hx : (∏ l∈faceSelected z i s, facePiece p z k l)∣facePart p z k i := by
        rw [←face_part_prod hp hz hk i]
        exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_left
      apply face_merge_step (Nat.pos_of_dvd_of_pos (residual_dvd ..) hu)
        (face_part_pos hp hz) hx ih
      rw [face_piece_mul hp hz hk hi,facePart,face_before_step hz hi,
        face_merge_lcm (coface_free_pos hp hi.1) (face_before_pos hp hz)]
      exact Nat.lcm_dvd (Nat.dvd_trans (corner_restrict (coface_free_pos hp hi.1) hu
        (hs i hm hi) (Nat.dvd_refl _)) (Nat.dvd_lcm_right ..)) (Nat.dvd_lcm_left ..)
    rwa [face_selected_skip hz hh]

theorem face_use_piece (hp : 0<p) (hz : 0<z) (hc : 0<c) (hi : 0< i) :
    faceUse (faceInput p z i) (residual c (faceBefore p z i)) v =
      facePiece p z (residual c v) i := by
  rw [faceUse,←residual_cancel hc,Nat.mul_comm (faceBefore ..),residual_cancel hc,
    face_piece_eq hp hz (Nat.pos_of_dvd_of_pos (residual_dvd ..) hc) hi]

end A211384Rounding
#print axioms A211384Rounding.face_piece_restrict
#print axioms A211384Rounding.face_use_piece
