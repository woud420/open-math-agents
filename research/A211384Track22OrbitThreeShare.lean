import A211384Track22OrbitThreeDivide

/-!
# Two pairwise quotient factors carry their shared part to all three values
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_three_share {u v : Nat}
    (hx : a x∣u) (hy : a x∣v)
    (ha : i*u=Nat.gcd b c) (hb : j*v=Nat.gcd b d)
    (ht : t∣Nat.gcd i j) :
    t*a x∣b ∧ t*a x∣c ∧ t*a x∣d := by
  have h₁ := Nat.mul_dvd_mul (Nat.dvd_trans ht (Nat.gcd_dvd_left ..)) hx
  have h₂ := Nat.mul_dvd_mul (Nat.dvd_trans ht (Nat.gcd_dvd_right ..)) hy
  rw [ha] at h₁
  rw [hb] at h₂
  exact ⟨Nat.dvd_trans h₁ (Nat.gcd_dvd_left ..),Nat.dvd_trans h₁ (Nat.gcd_dvd_right ..),
    Nat.dvd_trans h₂ (Nat.gcd_dvd_right ..)⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_three_share
