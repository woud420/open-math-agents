import A211384Track22FiniteCofacePart

/-!
# An exact factorization for any fixed threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_part_prod (hp : 0<p) (hz : 0<z) (hk : 0<k) (n : Nat) :
    (∏ i∈facePrefix z n, facePiece p z k i)=facePart p z k n := by
  induction n with
  | zero =>
    simp [facePart,faceBefore,faceOld,face_empty,residual]
  | succ i ih =>
    by_cases hi : CornerIndex z i
    · have hh : i∉facePrefix z i := fun he=>Nat.lt_irrefl _ ((face_mem hz).mp he).2
      rw [face_prefix_step hz hi,Finset.prod_insert hh,ih,face_piece_mul hp hz hk hi]
    unfold facePart faceBefore
    rw [face_prefix_skip hz hi]
    exact ih

theorem face_before_last (hp : IsPrime p) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) :
    faceBefore p z z=Q p z := by
  apply Nat.eq_of_mul_eq_mul_right (positive (Nat.zero_lt_of_lt hz))
  rw [quot]
  exact face_base_last hp hz he ha

theorem face_piece_prod (hp : IsPrime p) (hz : 1<z) (hk : 0<k)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) :
    (∏ i∈z.properDivisors, facePiece p z k i)=residual (Q p z) k := by
  have hz' := Nat.zero_lt_of_lt hz
  have hv : facePrefix z z=z.properDivisors := by
    ext i
    rw [face_mem hz',corner_row_iff hz']
    exact ⟨And.left,fun hi=>⟨hi,hi.2.1⟩⟩
  rw [←hv,face_part_prod (Nat.zero_lt_of_lt hp.large) hz' hk,facePart,
    face_before_last hp hz he ha]

end A211384Rounding
#print axioms A211384Rounding.face_part_prod
#print axioms A211384Rounding.face_before_last
#print axioms A211384Rounding.face_piece_prod
