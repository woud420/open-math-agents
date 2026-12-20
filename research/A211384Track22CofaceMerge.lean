import A211384Track22CofaceRaw

/-!
# Accounting for only a subset of successive increases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_merge_step (hu : 0<u) (hx : 0<x)
    (hi : i∣x) (hd : i∣u) (hk : k*x∣Nat.lcm x u) :
    k*i∣u := by
  have hh : k∣residual u i := by
    apply Nat.dvd_of_mul_dvd_mul_right hx
    apply Nat.dvd_trans hk
    apply Nat.lcm_dvd (Nat.dvd_mul_left ..)
    exact Nat.dvd_trans ((residual_spec hu).mp (Nat.dvd_refl _)) (Nat.mul_dvd_mul_left _ hi)
  apply Nat.dvd_trans (Nat.mul_dvd_mul_right hh _)
  exact corner_recover hu hd (Nat.dvd_refl _)

end A211384Rounding
#print axioms A211384Rounding.face_merge_step
