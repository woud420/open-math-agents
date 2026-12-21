import A211384Track22OrbitBowCarry

/-!
# When the inverse is one the half-index carry has a divisor independent of the upper term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_rounding {K F E D g T : Nat}
    (hd : D+1=K*g) (hg : F+g=E) (hr : r*D=F)
    (ht : F*T=k*E+r) (he : 0 < g) :
    residual g F ∣ T+1-k ∧
      g ∣ F*(T+1-k) := by
  have h₁ : F+r=r*(K*g) := by rw [←hd,Nat.mul_succ,hr]
  have h₂ : g ∣ F+r := by rw [h₁,←Nat.mul_assoc];exact Nat.dvd_mul_left ..
  have h₅ : g ∣ F*(T+1-k) := by
    rw [Nat.mul_sub,Nat.mul_succ,ht,←hg,Nat.mul_add,Nat.mul_comm F k]
    have h₆ := Nat.dvd_add (Nat.dvd_mul_left g k) h₂
    rwa [show k*F+k*g+r+F-k*F=k*g+(F+r) by omega]
  exact ⟨(residual_spec he).mpr (by rw [Nat.mul_comm];exact h₅),h₅⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_rounding
