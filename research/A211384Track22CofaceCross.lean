import A211384Track22CofacePair

/-!
# A cell uses both increments and consumes the remaining capacity
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_cross_left (u v c : Nat) : faceCross u v c∣u :=
  Nat.dvd_trans (residual_dvd ..) (residual_dvd ..)

theorem face_cross_capacity (hu : 0<u) : faceCross u v c∣c := by
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_dvd_of_pos (residual_dvd u c) hu)
  rw [face_cross_mul hu]
  exact Nat.dvd_trans (residual_dvd ..) (by
    rw [Nat.mul_comm];exact (residual_spec hu).mp (Nat.dvd_refl _))

theorem face_cross_excess (hu : 0<u) (hv : 0<v) : faceCross u v c∣residual (u*v) c :=
  ⟨_,(face_cross_bal hu hv).symm⟩

theorem face_cross_separate (hu : 0<u) (hv : 0<v) (hx : 0<x)
    (hd : b∣residual c (u*v)) :
    Nat.Coprime (faceCross u v c) (faceCross x y b) := by
  apply Nat.eq_one_of_dvd_one
  rw [←(show Nat.gcd (residual (u*v) c) (residual c (u*v))=1 from
    residual_coprime_pair (Nat.mul_pos hu hv))]
  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..) (face_cross_excess hu hv))
    (Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_trans (face_cross_capacity hx) hd))

end A211384Rounding
#print axioms A211384Rounding.face_cross_left
#print axioms A211384Rounding.face_cross_capacity
#print axioms A211384Rounding.face_cross_excess
#print axioms A211384Rounding.face_cross_separate
