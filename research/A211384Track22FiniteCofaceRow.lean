import A211384Track22FiniteCofaceOrder

/-!
# The product along a row equals its contribution to the denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_row_prod (hp : 0<p) (hq : 0<q) (hz : 0<z) (hc : 0<c)
    (hi : CornerIndex z i) (hd : Q p z∣c) (n : Nat) :
    (∏ j∈facePrefix z n, faceCell p q z c i j)=faceRow p q z c i n := by
  induction n with
  | zero =>
    have hv : faceInput p z i*faceBefore p z i∣c := by
      rw [(face_prefix_mul hp hq hz hi).1]
      apply Nat.dvd_trans _ hd
      apply (face_before_spec hp hz).mpr
      intro j hj _
      rw [quot]
      exact divides (Nat.mul_dvd_mul_left _ hj.2.2)
    rw [face_empty,Finset.prod_empty,faceRow,faceRoom]
    have he : faceBefore q z 0=1 := by simp [faceBefore,faceOld,face_empty]
    rw [he,Nat.mul_one]
    apply Eq.symm
    apply rise_unit (face_input_pos hp hi.1)
    apply Nat.dvd_of_mul_dvd_mul_right (face_before_pos hp hz)
    exact Nat.dvd_trans hv ((residual_spec hc).mp (Nat.dvd_refl _))
  | succ j ih =>
    by_cases hj : CornerIndex z j
    · have hh : j∉facePrefix z j := fun he=>Nat.lt_irrefl _ ((face_mem hz).mp he).2
      rw [face_prefix_step hz hj,Finset.prod_insert hh,ih,face_cell_step hp hq hz hc hi.1 hj]
    unfold faceRow faceRoom faceBefore
    rw [face_prefix_skip hz hj]
    exact ih

end A211384Rounding
#print axioms A211384Rounding.face_row_prod
