import A211384Track22FiniteOrbitTrade

/-!
# From a large fall at q to a lower bound for a(2z)
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_transfer (hu : 0<u) (hf : u≤d*b)
    (hd : d^17≤k^27) (hk : k*y^2≤6*u) :
    y^54≤6^27*u^10*b^17 := by
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_left hf 17) (Nat.le_refl ((y^2)^27))
  rw [Nat.mul_pow,Nat.mul_right_comm] at h₁
  have h₂ : d^17*(y^2)^27≤(6*u)^27 := le_trans (Nat.mul_le_mul_right _ hd) (by
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left hk 27)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=17) hu)
  rw [show y^54=(y^2)^27 by rw [←Nat.pow_mul]]
  exact le_trans h₁ (le_trans (Nat.mul_le_mul_right _ h₂) (le_of_eq (by ring)))

theorem Peak.orbit_transfer (h : Peak 2 q z) (hz : 2^34≤z)
    (hg : Q q z*a (z-1)<6*Q q (z-1)) (hq : 2^40≤q) :
    a (z-1)^54≤6^27*a (2*z)^10*a ((2*z+2)/3)^17 := by
  let d := (2*z+2)/3
  have hd : 1<d := by dsimp [d];omega
  have hl : 2*z≤3*d := by dsimp [d];omega
  have ht := h.orbit_seventeen hz hg hq hd (by dsimp [d];omega)
  have hf := term_mono hl
  rw [←quot 3 d] at hf
  exact A211384Rounding.orbit_transfer (positive (by omega)) hf ht
    (by unfold orbitCeiling;rw [Nat.mul_comm];exact Nat.mul_div_le _ _)

end A211384Rounding
#print axioms A211384Rounding.orbit_transfer
#print axioms A211384Rounding.Peak.orbit_transfer
