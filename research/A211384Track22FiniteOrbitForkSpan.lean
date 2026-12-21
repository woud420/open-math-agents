import A211384Track22FiniteOrbitForkCompare

/-!
# Sources over each divisor must span it
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_fork_small (_hy : 0<y) (hd : x∣y) (hl : x<y) :
    5*x≤4*y := by
  obtain ⟨r,hr⟩ := hd
  have h₁ : 1<r := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    rw [Nat.mul_one,←hr]
    exact hl
  have := Nat.mul_le_mul_left x (show 2≤r by omega)
  omega

theorem Peak.orbit_fork_span (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q)
    (ht : 0<t) (hl : t*a (z-1)<a (z-1)^(i-2))
    (hx : CornerIndex y x) (hv : CornerIndex y w)
    (ha : cofaceFree q z y∣t*Nat.lcm (cofaceFree q z x) (cofaceFree q z w)) :
    Nat.lcm x w=y ∧ z<q*w := by
  have hy := Nat.pos_of_mul_pos_left (show 0<d*y by omega)
  have hz' := Nat.zero_lt_of_lt h.base
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hp' := positive (show 0<z-1 by omega)
  have hj : 1< i-2 := Nat.lt_of_not_ge fun hh'=>not_lt_of_ge (le_trans
    (by simpa using Nat.pow_le_pow_right hp' hh') (Nat.le_mul_of_pos_left _ ht)) hl
  constructor
  · have h₁ := Nat.lcm_dvd hx.2.2 hv.2.2
    have h₂ := Nat.pos_of_dvd_of_pos h₁ hy
    apply le_antisymm (Nat.le_of_dvd hy h₁)
    by_contra! hn
    have h₃ := Nat.lcm_dvd (orbit_code_nested (z:=z) hq' hx.1 h₂ (Nat.dvd_lcm_left ..))
      (orbit_code_nested hq' hv.1 h₂ (Nat.dvd_lcm_right ..))
    exact h.orbit_fork_exclude hz hs hf hh hi hp hq hw hd he hg (by omega) ht
      (le_trans (Nat.le_mul_of_pos_right t hp') hl.le) h₂ (orbit_fork_small hy h₁ hn)
      (dvd_trans ha (Nat.mul_dvd_mul_left t h₃))
  by_contra! hn
  have h₁ : cofaceFree q z w≤a (z-1) := by
    rcases eq_or_lt_of_le hn with he'|he'
    · rw [cofaceFree,he',rise_unit (positive hz') (Nat.dvd_refl _)]
      exact hp'
    exact le_trans (Nat.le_of_dvd (positive (Nat.mul_pos hq' hv.1)) (residual_dvd ..))
      (term_mono (by omega))
  have h₂ := Nat.lcm_dvd (Nat.dvd_mul_left (cofaceFree q z x) (cofaceFree q z w))
    (Nat.dvd_mul_right ..)
  have h₃ := dvd_trans ha (Nat.mul_dvd_mul_left t h₂)
  rw [←Nat.mul_assoc] at h₃
  exact h.orbit_fork_exclude hz hs hf hh hi hp hq hw hd he hg (by omega)
    (Nat.mul_pos ht (coface_free_pos hq' hv.1)) (le_trans (Nat.mul_le_mul_left t h₁) hl.le)
    hx.1 (orbit_fork_small hy hx.2.2 hx.2.1) h₃

end A211384Rounding
#print axioms A211384Rounding.orbit_fork_small
#print axioms A211384Rounding.Peak.orbit_fork_span
