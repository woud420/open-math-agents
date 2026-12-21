import A211384Track22OrbitThreeShare

/-!
# Retaining the median exponent at every prime simultaneously
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_three_take {u v w : Nat}
    (hx : a x∣u) (hy : a x∣v) (hz : a x∣w)
    (ha : i*u=Nat.gcd b c) (hb : j*v=Nat.gcd b d) (hc : k*w=Nat.gcd c d) :
    let t := Nat.lcm (Nat.gcd i j) (Nat.lcm (Nat.gcd i k) (Nat.gcd j k))
    t*a x∣b ∧ t*a x∣c ∧ t*a x∣d := by
  obtain ⟨h₁,h₂,h₃⟩ := orbit_three_share hx hy ha hb (Nat.dvd_refl _)
  rw [Nat.gcd_comm b c] at ha
  obtain ⟨h₄,h₅,h₆⟩ := orbit_three_share hx hz ha hc (Nat.dvd_refl _)
  rw [Nat.gcd_comm b d] at hb
  rw [Nat.gcd_comm c d] at hc
  obtain ⟨h₇,h₈,h₉⟩ := orbit_three_share hy hz hb hc (Nat.dvd_refl _)
  dsimp only
  rw [←Nat.lcm_mul_right,←Nat.lcm_mul_right]
  exact ⟨Nat.lcm_dvd h₁ (Nat.lcm_dvd h₅ h₈),
    Nat.lcm_dvd h₂ (Nat.lcm_dvd h₄ h₉),Nat.lcm_dvd h₃ (Nat.lcm_dvd h₆ h₇)⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_three_take
