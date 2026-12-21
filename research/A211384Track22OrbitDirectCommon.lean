import A211384Track22OrbitDirectSquare

/-!
# The entire common term factor is paid before any defect in the direct residue test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_common {F E K W : Nat} (hk : 0 < K) (he : F < E)
    (hs : W*E=K*(F+1)) :
    Nat.gcd E F ∣ K ∧ residual K E ∣ K-W ∧
      residual E K ∣ E-F-1 := by
  have h₀ := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left E F) W
  rw [hs,Nat.mul_succ] at h₀
  have h₁ := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right E F) K
  have h₂ := (Nat.dvd_add_iff_right h₁).mpr h₀
  have h₃ : residual K E ∣ W := (residual_spec (by omega : 0 < K)).mpr (by
    rw [hs];exact Nat.dvd_mul_right ..)
  have h₄ := Nat.dvd_sub (Nat.dvd_mul_left E K) (show E ∣ K*(F+1) by rw [←hs];exact Nat.dvd_mul_left ..)
  have h₅ := Nat.mul_le_mul_left K he
  rw [Nat.mul_succ] at h₄ h₅
  refine ⟨h₂,Nat.dvd_sub (residual_dvd ..) h₃,(residual_spec (by omega : 0 < E)).mpr ?_⟩
  rw [Nat.mul_comm _ K,Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.sub_sub]
  exact h₄

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_common
