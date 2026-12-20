import A211384Track22FiniteCofaceMid

/-!
# A prescribed odd depth occurs on a unique earlier diagonal
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_odd_trace (hp : IsPrime p) (hz : 1<z) (hb : 0<b)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z))
    (ht : IsPrime t) (hn : (residual (requirement p p z) b).factorization t=2*n+1) :
    ∃ i, CornerIndex z i ∧ t∣multiplier (p*i) ∧ t∣residual (lossDiv p p i) b ∧
      (faceTrim p z i).factorization t≤n ∧
      ∀ j, CornerIndex z j → j< i → n<(faceTrim p z j).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt hz
  obtain ⟨i,hi,hd⟩ := face_odd_cell hp hz hb he ha ht hn
  obtain ⟨hl,hr⟩ := face_mid_bound hp.large hz' hb hi ht hn hd
  refine ⟨i,hi,Nat.dvd_trans hd (Nat.dvd_trans (face_cell_charge hp hp hz' hi hi)
    (Nat.gcd_dvd_left ..)),?_,hl,?_⟩
  · have hv := Nat.dvd_trans hd (face_cell_raw hp.large hp' hz' hb hi.1 hi.1)
    apply Nat.dvd_trans hv
    have hh := positive (Nat.mul_pos hp' hi.1)
    rw [loss_terms hp' hp' hi.1]
    apply share_cancel (Nat.mul_pos hh hh) (Nat.mul_pos hh hh)
    rw [←loss_terms hp' hp' hi.1]
    exact corner_earlier hp' hp' hi.1 hi.1 hi.1 hi.2.1 hi.2.2 (Nat.dvd_refl _) (Nat.dvd_refl _)
  intro j hj hj'
  have hv : cofaceFree p z j∣faceBefore p z i :=
    Finset.dvd_lcm (f:=cofaceFree p z) ((face_mem hz').mpr ⟨hj,hj'⟩)
  have hl' := joint_value_dvd (coface_free_pos hp' hj.1) (face_before_pos hp' hz') hv t
  rw [face_trim_eq hp' hz' hj.2.2,joint_value_residual (q_pos hp' hz')
    (coface_free_pos hp' hj.1)]
  omega

end A211384Rounding
#print axioms A211384Rounding.face_odd_trace
