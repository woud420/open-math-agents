import A211384Track22FiniteCofaceTrace

/-!
# The least divisor carrying each level and its earlier prefix
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_mark_exists (hp : IsPrime p) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z))
    (ht : IsPrime t) (hn : n<(Q p z).factorization t) :
    ∃ i, FaceMark p z t n i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt hz
  have hv := q_pos hp' hz'
  have hw : ∃ i, CornerIndex z i ∧ (faceTrim p z i).factorization t≤n := by
    obtain ⟨b,hb,hk,hb'⟩ := joint_value_cut hv ht ((Q p z).factorization t-1)
    by_contra! hx
    have hd : Q p z∣b := by
      rw [face_old_exact hp hz he ha]
      apply Finset.lcm_dvd
      intro i hi
      have hu := ((prime_rows_iff hz').mp hi).1
      have hh := hx i hu
      rw [face_trim_eq hp' hz' hu.2.2,joint_value_residual hv (coface_free_pos hp' hu.1)] at hh
      exact hb' _ (coface_free_pos hp' hu.1) (coface_free_dvd hp' hz' hu.2.2) (by omega)
    have := joint_value_dvd hv hb hd t
    omega
  classical
  refine ⟨Nat.find hw,(Nat.find_spec hw).1,(Nat.find_spec hw).2,?_⟩
  intro j hj hh
  exact Nat.lt_of_not_ge fun he=>Nat.find_min hw hh ⟨hj,he⟩

theorem FaceMark.before (h : FaceMark p z t n i) (hp : 0<p) (hz : 0<z)
    (ht : IsPrime t) (hn : n<(Q p z).factorization t) :
    n+(faceBefore p z i).factorization t<(Q p z).factorization t := by
  have hu := q_pos hp hz
  obtain ⟨b,hb,hk,hb'⟩ := joint_value_cut hu ht ((Q p z).factorization t-n-1)
  have hd : faceBefore p z i∣b := by
    unfold faceBefore faceOld
    apply Finset.lcm_dvd
    intro j hj
    obtain ⟨hj,hj'⟩ := (face_mem hz).mp hj
    have hv := h.2.2 j hj hj'
    rw [face_trim_eq hp hz hj.2.2,joint_value_residual hu (coface_free_pos hp hj.1)] at hv
    exact hb' _ (coface_free_pos hp hj.1) (coface_free_dvd hp hz hj.2.2) (by omega)
  have := joint_value_dvd (face_before_pos hp hz) hb hd t
  omega

end A211384Rounding
#print axioms A211384Rounding.face_mark_exists
#print axioms A211384Rounding.FaceMark.before
