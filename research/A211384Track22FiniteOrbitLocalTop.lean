import A211384Track22FiniteOrbitLocalPower

/-!
# The comparison at two works for every earlier doubling of the block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_local_top (h : Peak p q z) (hz : w<z) (hi : 3≤ i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i*(z-w)≤w) :
    a z^(i+1)<a w^i*a (3*z) := by
  have h₀ := Nat.le_self_pow (by decide : (2:Nat)≠0) i
  have h₁ := Nat.mul_le_mul_left q hz.le
  have h₂ : 24*(i*w)≤p*q*z := by
    rw [←Nat.mul_assoc,Nat.mul_assoc p q]
    exact Nat.mul_le_mul (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega)) h₁)
  have hv := Nat.pow_le_pow_left hi 2
  have hw' := Nat.le_mul_of_pos_right (8*i) (by omega : 0<z-w)
  obtain ⟨u,v,hu,hv,ho,ha,hb,hl⟩ := slow_peak_fit (by omega : 60≤p) (by omega : 60≤q) (by omega : 24≤z)
  have h₃ := Nat.le_mul_of_pos_left w (by omega : 0< i)
  have h₄ := h.orbit_step (by omega : 1<3*z) hu hv (.inl ho)
    ha hb (by decide : 0<2) (by omega : 1< i*w) (by omega)
  rw [Nat.pow_succ]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (h.orbit_local_double (by omega) hp hq hz hw)) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left h₄ (Nat.pow_pos (positive (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_local_top
