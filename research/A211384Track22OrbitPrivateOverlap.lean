import A211384Track22OrbitForkSpacing

/-!
# A single earlier term pays for the entire intersection of two rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_private_overlap (hd : d∣z) (hj : j∣z) (he : x∣z/d) (hf : x∣z/j) :
    a (q*x)∣a (q*(z/Nat.lcm d j)) := by
  have h₁ := (Nat.dvd_div_iff_mul_dvd hd).mp he
  have h₂ := (Nat.dvd_div_iff_mul_dvd hj).mp hf
  have h₃ := Nat.dvd_trans he (Nat.div_dvd_of_dvd hd)
  rw [Nat.mul_comm] at h₁ h₂
  have h₄ := Nat.lcm_dvd ((Nat.dvd_div_iff_mul_dvd h₃).mpr h₁)
    ((Nat.dvd_div_iff_mul_dvd h₃).mpr h₂)
  apply divides
  apply Nat.mul_dvd_mul_left
  rw [Nat.dvd_div_iff_mul_dvd (Nat.lcm_dvd hd hj),Nat.mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd h₃).mp h₄

theorem orbit_private_cost (hz : 0<z) (hd : d∣z) (hj : j∣z)
    (hl : q<Nat.lcm d j) : a (q*(z/Nat.lcm d j))≤a (z-1) := by
  have h₁ := Nat.lcm_dvd hd hj
  have h₂ := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h₁) hz
  have h₃ := Nat.mul_lt_mul_of_pos_right hl h₂
  rw [Nat.mul_div_cancel' h₁] at h₃
  exact term_mono (by omega)

end A211384Rounding
#print axioms A211384Rounding.orbit_private_overlap
#print axioms A211384Rounding.orbit_private_cost
