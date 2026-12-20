import A211384Track22FiniteCofaceNet

/-!
# The final divisor prefix recovers the opposite pitch
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_base_last (hp : IsPrime p) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) :
    faceBase p z z=a (p*z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt hz
  have hd : faceBefore p z z=Q p z := by
    apply Nat.dvd_antisymm
    · exact (face_before_spec hp' hz').mpr fun j hj _=>by
        rw [quot];exact divides (Nat.mul_dvd_mul_left _ hj.2.2)
    rw [face_old_exact hp hz he ha]
    unfold faceOld
    apply Finset.lcm_dvd
    intro j hj
    have hi := ((prime_rows_iff hz').mp hj).1
    exact Finset.dvd_lcm (f:=cofaceFree p z) ((face_mem hz').mpr ⟨hi,hi.2.1⟩)
  rw [faceBase,hd,quot]

theorem face_top_last (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    faceTop p q z z=modulus (p*q*z) := by
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have hd : faceAfter p q z z=K p (q*z) := by
    apply Nat.dvd_antisymm
    · unfold faceAfter faceNext
      apply Finset.lcm_dvd
      intro j hj
      have hi := ((face_mem hz').mp hj).1
      exact coface_ask_dvd hq' hp.large hz' hi.1 hi.2.1 hi.2.2
    rw [face_new_exact hp hq hz he ha hb]
    unfold faceNext
    apply Finset.lcm_dvd
    intro j hj
    have hi := ((prime_rows_iff hz').mp hj).1
    exact Finset.dvd_lcm (f:=cofaceAsk q p z) ((face_mem hz').mpr ⟨hi,hi.2.1⟩)
  rw [faceTop,hd,pitch hp.large (Nat.mul_pos hq' hz'),Nat.mul_assoc p q]

theorem face_ratio_last (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    faceRatio p q z z=K q (p*z) := by
  rw [faceRatio,face_base_last hp hz he ha,face_top_last hp hq hz he ha hb,
    Nat.mul_comm p q,Nat.mul_assoc q p];rfl

end A211384Rounding
#print axioms A211384Rounding.face_base_last
#print axioms A211384Rounding.face_top_last
#print axioms A211384Rounding.face_ratio_last
