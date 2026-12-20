import A211384Track22CofaceCross

/-!
# Removing the two previously accounted factors from a cell
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_cross_raw (hu : 0<u) (hv : 0<v) (hc : 0<c) :
    faceCross (residual u x) (residual v y) (residual c (x*y))∣residual (u*v) c := by
  have hu' := Nat.pos_of_dvd_of_pos (residual_dvd u x) hu
  have hv' := Nat.pos_of_dvd_of_pos (residual_dvd v y) hv
  let d := faceCross (residual u x) (residual v y) (residual c (x*y))
  have h₁ : Nat.Coprime d (residual x u) := by
    apply Nat.eq_one_of_dvd_one
    rw [←(show Nat.gcd (residual u x) (residual x u)=1 from residual_coprime_pair hu)]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..) (face_cross_left ..))
      (Nat.gcd_dvd_right ..)
  have h₂ : Nat.Coprime d (residual y v) := by
    unfold d
    rw [face_cross_symm hu' hv']
    apply Nat.eq_one_of_dvd_one
    rw [←(show Nat.gcd (residual v y) (residual y v)=1 from residual_coprime_pair hv)]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..) (face_cross_left ..))
      (Nat.gcd_dvd_right ..)
  apply (h₁.mul_right h₂).dvd_of_dvd_mul_left
  apply Nat.dvd_trans (face_cross_excess hu' hv')
  apply (residual_spec (Nat.mul_pos hu' hv')).mpr
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos (Nat.gcd_pos_of_pos_left x hu)
    (Nat.gcd_pos_of_pos_left y hv))
  rw [Nat.mul_mul_mul_comm (residual u x),residual_mul,residual_mul]
  apply Nat.dvd_trans ((residual_spec (Nat.mul_pos hu hv)).mp (Nat.dvd_refl _))
  have hh := (residual_spec hc (v:=x*y)).mp (Nat.dvd_refl _)
  have h₃ : residual x u*Nat.gcd u x=x := by rw [Nat.gcd_comm,residual_mul]
  have h₄ : residual y v*Nat.gcd v y=y := by rw [Nat.gcd_comm,residual_mul]
  have h₅ := Nat.mul_dvd_mul_left (residual (u*v) c) hh
  refine Nat.dvd_trans h₅ ⟨1,?_⟩
  rw [Nat.mul_one]
  calc
    _ = residual (u*v) c*(residual c (x*y)*((residual x u*Nat.gcd u x)*
        (residual y v*Nat.gcd v y))) := by ac_rfl
    _ = _ := by rw [h₃,h₄]

end A211384Rounding
#print axioms A211384Rounding.face_cross_raw
