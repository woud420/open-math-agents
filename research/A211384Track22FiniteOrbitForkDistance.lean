import A211384Track22FiniteOrbitForkPool

/-!
# Separation of the source sets for close deletion sizes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_fork_disjoint (hz : 1<z) (hd : d∣z) (hj : j∣z)
    (hl : q*z<Nat.lcm d j*(z-1)) :
    Disjoint (orbitForkSet q z b d) (orbitForkSet q z b j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hv,hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hv',ha,_⟩ := Finset.mem_filter.mp hv
  have hz' := Nat.zero_lt_of_lt hz
  have hb := (Nat.mem_divisors.mp hv').1
  have he := (Finset.mem_filter.mp hy).2
  have h₁ := (Nat.dvd_div_iff_mul_dvd hd).mp hx'
  have h₂ := (Nat.dvd_div_iff_mul_dvd hj).mp he
  rw [Nat.mul_comm] at h₁ h₂
  have h₃ := Nat.lcm_dvd ((Nat.dvd_div_iff_mul_dvd hb).mpr h₁)
    ((Nat.dvd_div_iff_mul_dvd hb).mpr h₂)
  have h₄ := Nat.le_of_dvd hz' ((Nat.dvd_div_iff_mul_dvd hb).mp h₃)
  have h₅ := Nat.mul_le_mul_left (Nat.lcm d j) ha
  rw [Nat.mul_left_comm,Nat.mul_comm (Nat.lcm ..) x] at h₅
  exact Nat.not_lt_of_ge (le_trans h₅ (Nat.mul_le_mul_left q h₄)) hl

theorem orbit_fork_distance (hz : 1<z) (hd : d∣z) (hj : j∣z)
    (hm : d<j) (hl : (q*z/(z-1))*(j-d)<d*j) :
    q*z<Nat.lcm d j*(z-1) := by
  have h₁ := Nat.lcm_dvd hd hj
  have hz' := Nat.zero_lt_of_lt hz
  have hx := Nat.div_dvd_of_dvd h₁
  have h₂ := Nat.pos_of_dvd_of_pos hx hz'
  have h₃ : z/Nat.lcm d j∣z/d := (Nat.dvd_div_iff_mul_dvd hd).mpr
    (dvd_trans (Nat.mul_dvd_mul_right (Nat.dvd_lcm_left ..) _) (by rw [Nat.mul_div_cancel' h₁]))
  have h₄ : z/Nat.lcm d j∣z/j := (Nat.dvd_div_iff_mul_dvd hj).mpr
    (dvd_trans (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right ..) _) (by rw [Nat.mul_div_cancel' h₁]))
  by_contra! hn
  have h₅ := (Nat.le_div_iff_mul_le (show 0<z-1 by omega)).mpr hn
  apply Nat.not_le_of_gt hl
  apply orbit_fork_spacing hz h₂ hd h₃ hj h₄ _ hm
  have h₆ := Nat.mul_le_mul_right (z/Nat.lcm d j) h₅
  rw [Nat.mul_div_cancel' h₁] at h₆
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_fork_disjoint
#print axioms A211384Rounding.orbit_fork_distance
