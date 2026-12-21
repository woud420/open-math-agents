import A211384Track22OrbitBowSupport

/-!
# A lower bound for the test modulus using only the half-index terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_automatic {K F E g : Nat} (hk : 0 < K)
    (hv : 0 < g) (hg : E=F+g) :
    E ≤ residual (residual E (K*F)) K * (K*(K*g)) := by
  have h₀ := Nat.gcd_dvd_left E (K*F)
  have h₁ := Nat.gcd_dvd_right E (K*F)
  have h₂ := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd h₀ K) h₁
  rw [hg,Nat.mul_add,Nat.add_sub_cancel_left] at h₂
  have h₃ := Nat.le_of_dvd (Nat.mul_pos hk (by omega : 0 < g)) h₂
  rw [←hg] at h₃
  have h₄ := Nat.gcd_le_right (residual E (K*F)) hk
  have hh := Nat.mul_le_mul_left (residual (residual E (K*F)) K) (Nat.mul_le_mul h₄ h₃)
  rw [←Nat.mul_assoc,residual_mul,residual_mul] at hh
  exact hh

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_automatic
