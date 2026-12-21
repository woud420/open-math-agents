import A211384Track22FiniteOrbitCodeFit

/-!
# A pair covering the quotient must span the whole index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_code_nested (hq : 0<q) (hx : 0<x) (hy : 0<y) (hd : x∣y) :
    cofaceFree q z x∣cofaceFree q z y := by
  exact (residual_spec (positive (Nat.mul_pos hq hx))).mpr
    (dvd_trans (divides (Nat.mul_dvd_mul_left q hd))
      ((residual_spec (positive (Nat.mul_pos hq hy))).mp (Nat.dvd_refl _)))

theorem Peak.orbit_code_full (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*a (z-1)<a (z-1)^(i-2))
    (hx : CornerIndex z x) (hy : CornerIndex z y)
    (hd : Q q z∣t*Nat.lcm (cofaceFree q z x) (cofaceFree q z y)) :
    Nat.lcm x y=z ∧ z<q*x := by
  have hv := positive (show 0<z-1 by omega)
  have he : 1< i-2 := Nat.lt_of_not_ge fun hh'=>not_lt_of_ge (le_trans
    (by simpa using Nat.pow_le_pow_right hv hh') (Nat.le_mul_of_pos_left _ ht)) hl
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have ht' := Nat.le_mul_of_pos_right t hv
  have hf' := coface_free_pos (z:=z) hq' hx.1
  constructor
  · have h₁ := Nat.lcm_dvd hx.2.2 hy.2.2
    have h₂ := Nat.pos_of_dvd_of_pos h₁ (show 0<z by omega)
    apply le_antisymm (Nat.le_of_dvd (by omega) h₁)
    by_contra! hn
    have h₃ := Nat.lcm_dvd (orbit_code_nested (z:=z) hq' hx.1 h₂ (Nat.dvd_lcm_left ..))
      (orbit_code_nested hq' hy.1 h₂ (Nat.dvd_lcm_right ..))
    exact h.orbit_code_single hz hs hf hh (by omega : 2≤ i) (by omega) (by omega)
      (by omega) ⟨h₂,hn,h₁⟩ ht (by omega) (dvd_trans hd (Nat.mul_dvd_mul_left t h₃))
  by_contra! hn
  have h₁ : cofaceFree q z x≤a (z-1) := by
    rcases eq_or_lt_of_le hn with ha|ha
    · rw [cofaceFree,ha,rise_unit (positive (by omega)) (Nat.dvd_refl _)]
      exact hv
    exact le_trans (Nat.le_of_dvd (positive (Nat.mul_pos hq' hx.1)) (residual_dvd ..))
      (term_mono (by omega))
  have h₂ := Nat.lcm_dvd (Nat.dvd_mul_right (cofaceFree q z x) (cofaceFree q z y))
    (Nat.dvd_mul_left ..)
  have h₃ := dvd_trans hd (Nat.mul_dvd_mul_left t h₂)
  rw [←Nat.mul_assoc] at h₃
  exact h.orbit_code_single hz hs hf hh (by omega : 2≤ i) (by omega) (by omega)
    (by omega) hy (Nat.mul_pos ht hf') (le_trans (Nat.mul_le_mul_left t h₁) hl.le) h₃

end A211384Rounding
#print axioms A211384Rounding.orbit_code_nested
#print axioms A211384Rounding.Peak.orbit_code_full
