import A211384Track22FiniteCofaceThreshold

/-!
# One diagonal factor for each prime with odd multiplicity
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_odd_cell (hp : IsPrime p) (hz : 1<z) (hb : 0<b)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z))
    (ht : IsPrime t) (hn : (residual (requirement p p z) b).factorization t=2*n+1) :
    ∃ i, CornerIndex z i ∧ t∣faceCell p p z (faceLimit p p z b) i i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt hz
  have hv : 0<requirement p p z := by
    rw [need_eq hp.large hp' hz']
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp' hz')
  have hw := Nat.pos_of_dvd_of_pos (residual_dvd (requirement p p z) b) hv
  obtain ⟨w,hw'⟩ := face_diagonal hp hz hb he ha
  rw [hw'] at hw hn
  have hd : t∣faceDiagonal p z b := by
    by_contra h
    rw [joint_value_mul (Nat.pos_of_mul_pos_right hw) (Nat.pos_of_mul_pos_left hw),
      joint_value_pow,Nat.factorization_eq_zero_of_not_dvd h] at hn
    omega
  obtain ⟨i,hi,hc⟩ := ((Nat.prime_iff.mp (prime_iff.mp ht)).dvd_finsetProd_iff _).mp hd
  exact ⟨i,(corner_row_iff hz').mp hi,hc⟩

theorem face_cell_unique (hp : 0<p) (hz : 0<z) (hc : 0<c)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (ht : 1<t)
    (hd : t∣faceCell p p z c i i) (he : t∣faceCell p p z c j j) : i=j := by
  by_contra hh
  have hf : Nat.Coprime (faceCell p p z c i i) (faceCell p p z c j j) := by
    rcases Nat.lt_or_gt_of_ne hh with hl|hl
    · exact face_order hp hp hz hc hi hi hl hl
    exact (face_order hp hp hz hc hj hj hl hl).symm
  exact Nat.ne_of_gt ht (Nat.eq_one_of_dvd_one (by rw [←hf.gcd_eq_one];exact Nat.dvd_gcd hd he))

end A211384Rounding
#print axioms A211384Rounding.face_odd_cell
#print axioms A211384Rounding.face_cell_unique
