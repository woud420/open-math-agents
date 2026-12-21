import A211384Track22OrbitFinalWindow
import A211384Track22OriginCornerSquare
import A211384Track22OriginCornerRiseShare

/-!
# Separating the two essential factors after cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_final_part (hx : 0<x) (_ht : 0<t)
    (hd : x∣t*Nat.lcm u v) (hu : 0<u) (_hv : 0<v) :
    residual (residual x t) v∣residual u v ∧
    x∣t*residual (residual x t) v*v := by
  have he := Nat.pos_of_dvd_of_pos (residual_dvd x t) hx
  constructor
  · apply (residual_spec he).mpr
    rw [rise_residual_lcm hu]
    exact (residual_spec hx).mpr (by rwa [Nat.mul_comm])
  rw [Nat.mul_assoc,Nat.mul_comm t]
  exact (residual_spec hx).mp ((residual_spec he).mp (Nat.dvd_refl _))

theorem orbit_final_distinct (hx : 0<x) (ht : 0<t)
    (hd : x∣t*Nat.lcm u v) (hu : 0<u) (hv : 0<v) :
    Nat.Coprime (residual (residual x t) v) (residual (residual x t) u) := by
  have hh := orbit_final_part hx ht hd hu hv
  rw [Nat.lcm_comm] at hd
  have he := orbit_final_part hx ht hd hv hu
  exact (coprime_sub he.1 (coprime_sub hh.1 (residual_coprime_pair hu)).symm).symm

end A211384Rounding
#print axioms A211384Rounding.orbit_final_part
#print axioms A211384Rounding.orbit_final_distinct
