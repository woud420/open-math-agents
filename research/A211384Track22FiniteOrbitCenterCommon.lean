import A211384Track22FiniteOrbitCenterGap

/-!
# Keeping every prime power common to a family of exceptional factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def orbitCommon (p z : Nat) (l : Finset Nat) :=
  residual (Q p z) (l.lcm (fun r=>faceTrim p z (z/r)))

theorem orbit_common_dvd (hp : 0<p) (hz : 0<z) (hr : r∈l) (hd : r∣z) :
    orbitCommon p z l∣cofaceFree p z (z/r) := by
  apply (residual_spec (q_pos hp hz)).mpr
  have hh := face_trim_mul hp hz (Nat.div_dvd_of_dvd hd)
  rw [←hh,Nat.mul_comm (faceTrim ..)]
  exact Nat.mul_dvd_mul_left _ (Finset.dvd_lcm (f:=fun t=>faceTrim p z (z/t)) hr)

theorem orbit_center_trim (hp : 0<p) (hz : 0<z) (hd : r∣z) :
    faceTrim p z (z/r)∣Q r (p*(z/r)) := by
  have ht := face_trim_gap hp hz (Nat.div_dvd_of_dvd hd)
  rw [faceGap] at ht
  rw [Q,Nat.mul_left_comm r p,Nat.mul_div_cancel' hd]
  exact ht

end A211384Rounding
#print axioms A211384Rounding.orbit_common_dvd
#print axioms A211384Rounding.orbit_center_trim
