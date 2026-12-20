import A211384Track22FiniteCofaceSubset

/-!
# A joint bound on the factors in selected columns of one row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_cell_restrict (hp : 0<p) (hq : 0<q) (hz : 0<z) (hc : 0<c)
    (hi : CornerIndex z i) (hdc : Q p z∣c) (s : Finset Nat)
    (hs : ∀ j∈s, CornerIndex z j → cofaceFree q z j∣v) (n : Nat) :
    (∏ j∈faceSelected z n s, faceCell p q z c i j)∣
      faceUse (faceInput p z i) (residual c (faceBefore p z i)) v := by
  induction n with
  | zero => simp [faceSelected,face_empty]
  | succ j ih =>
    by_cases hh : CornerIndex z j ∧ j∈s
    · obtain ⟨hj,hm⟩ := hh
      rw [face_selected_step hz hj hm,Finset.prod_insert (face_selected_before hz)]
      have hx : (∏ l∈faceSelected z j s, faceCell p q z c i l)∣faceRow p q z c i j := by
        rw [←face_row_prod hp hq hz hc hi hdc j]
        exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_left
      apply face_merge_step (face_use_pos (face_input_pos hp hi.1))
        (Nat.pos_of_dvd_of_pos (residual_dvd ..) (face_input_pos hp hi.1) :
          0<faceRow p q z c i j) hx ih
      rw [face_cell_step hp hq hz hc hi.1 hj,face_row_use hc,face_row_use hc,face_before_step hz hj,
        Nat.lcm_comm (cofaceFree ..)]
      have hd := Nat.pos_of_dvd_of_pos (residual_dvd c (faceBefore p z i)) hc
      apply Nat.dvd_trans (face_use_merge (face_input_pos hp hi.1) hd (face_before_pos hq hz)
        (coface_free_pos hq hj.1))
      exact Nat.lcm_dvd (Nat.dvd_lcm_left ..) (Nat.dvd_trans
        (face_use_mono (face_input_pos hp hi.1) hd (hs j hm hj)) (Nat.dvd_lcm_right ..))
    rwa [face_selected_skip hz hh]

end A211384Rounding
#print axioms A211384Rounding.face_cell_restrict
