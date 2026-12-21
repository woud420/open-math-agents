import A211384Track22FiniteOrbitAllUniform
import A211384Track22OrbitTrimPair
import A211384Track22OrbitTrimFamily

/-!
# Keeping the gcd when one of two indices is below the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_trim_two (h : Peak p q z)
    (hi : 3≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hu : 2*u≤q*z) (hv : v≤z-1)
    (ha : a (z-1)^2≤a z)
    (ht : 0<t) (hd : a (q*z)∣t*a z*Nat.lcm (a u) (a v))
    (hu' : 0<u) (hv' : 0<v) :
    a (z-1)^(i-3)*Nat.gcd (a u) (a v)≤t := by
  have hz := h.base
  have hq' := h.pair.right.large
  have h₁ : a z^i*a u≤a (z-1)^i*a (q*z) := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
    exact h.orbit_mixed_middle (by omega) hp hq hw hu (Nat.mul_le_mul_right _ (by decide : 5≤6))
  have h₂ := Nat.mul_le_mul h₁ (term_mono hv)
  have h₃ : 0<Nat.gcd (a u) (a v) := Nat.gcd_pos_of_pos_left _ (positive hu')
  refine orbit_trim_pair (positive (by omega)) (positive (by omega))
    (positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))) hi ha ?_ ?_ ?_ ht (positive hu') (positive hv')
  · rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₂ (Nat.le_of_eq (by ac_rfl)))
  · rw [←Nat.gcd_mul_lcm (a u) (a v),Nat.mul_div_cancel_left _ h₃]
    exact hd
  rw [←Nat.gcd_mul_lcm (a u) (a v)]
  exact Nat.dvd_mul_right ..

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_trim_two
