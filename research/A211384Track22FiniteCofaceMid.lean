import A211384Track22FiniteCofaceParity

/-!
# An odd exponent determines the place where half its mass is crossed
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_mid_bound (hp : 1<p) (hz : 0<z) (hb : 0<b) (hi : CornerIndex z i)
    (ht : IsPrime t) (hn : (residual (requirement p p z) b).factorization t=2*n+1)
    (hd : t∣faceCell p p z (faceLimit p p z b) i i) :
    (faceTrim p z i).factorization t≤n ∧
    n<(Q p z).factorization t-(faceBefore p z i).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp
  have hu := q_pos hp' hz
  have hh := face_limit_pos hp hp' hz hb
  have hv := face_before_pos (n:=i) hp' hz
  have hj := face_trim_pos hp' hz hi.2.2
  have hs : 0<residual (requirement p p z) b := by
    rw [←face_limit_pair hp hp hz b]
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos hu hu)
  have h₁ := Nat.dvd_trans hd (face_cell_raw hp hp' hz hb hi.1 hi.1)
  rw [face_trim_exact hp hp hz hb hi.2.2 hi.2.2] at h₁
  have h₂ : t∣faceRoom p p z (faceLimit p p z b) i i :=
    Nat.dvd_trans hd (face_cross_capacity (face_input_pos hp' hi.1))
  have ht' (d : Nat) (h : 0<d) (hv : t∣d) : 0<d.factorization t := by
    have ha := joint_value_dvd (Nat.zero_lt_of_lt ht.large) h hv t
    rwa [Nat.Prime.factorization_self (prime_iff.mp ht)] at ha
  have hl := ht' _ (Nat.pos_of_dvd_of_pos (residual_dvd ..) hs) h₁
  have hr := ht' _ (Nat.pos_of_dvd_of_pos (residual_dvd ..) hh) h₂
  rw [joint_value_residual hs (Nat.mul_pos hj hj),joint_value_mul hj hj,hn] at hl
  rw [←face_limit_pair hp hp hz b,joint_value_residual (Nat.mul_pos hu hu) hh,
    joint_value_mul hu hu] at hn
  rw [joint_value_residual hh (Nat.mul_pos hv hv),joint_value_mul hv hv] at hr
  omega

end A211384Rounding
#print axioms A211384Rounding.face_mid_bound
