import A211384Track22FiniteOrbitShadePack

/-!
# The overlap test applies even to a prime row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_shade_under (hq : 1<q) (hz : 1<z)
    (hd : y∣z) (hy : 1<y)
    (hw : ScaleWidth q (orbitShadeBase y (orbitShade q z y)) (j+1)) :
    orbitPrivateRest q z y*a (Nat.sqrt y)^j≤a (z-1)^(j+1) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp := Nat.zero_lt_of_lt hq
  have hs : orbitShade q z y⊆y.primeFactors := Finset.filter_subset _ _
  have hb := Nat.lt_of_lt_of_le (Nat.sqrt_lt_self hy) (Nat.le_of_dvd hz' hd)
  have ht := hw.roots hq
    (z:=z-1) (b:=Nat.sqrt y) (by
      intro x hx
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(tie_mass_div (hs hr)).1,by have := (Finset.mem_filter.mp hr).2;omega⟩)
    (by omega) (by omega) (fun _ hx _ hu hl=>orbit_shade_roots hs hx hu hl)
  rw [orbit_shade_image hs] at ht
  rw [orbit_shade_identity hp hz']
  apply le_trans _ ht
  apply Nat.mul_le_mul_right
  apply Finset.prod_le_prod'
  intro r hr
  have h₀ := (tie_mass_div (hs hr)).1
  exact Nat.le_of_dvd (q_pos hp h₀)
    (orbit_shade_divides hp h₀ (dvd_trans
      (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp (hs hr)).2.1) hd))

theorem orbit_shade_quiet (h : ScaleWidth q (orbitShadeBase y (orbitShade q z y)) (j+1))
    (hq : 1<q) (hz : 1<z) (hd : y∣z) (hy : 1<y)
    (hm : multiplier (q*y)≤a (Nat.sqrt y)^j)
    (hi : j+5≤ i) (hx : 1<a (z-1)) :
    multiplier (q*y)*orbitPrivateRest q z y*a (z-1)<a (z-1)^(i-2) := by
  have h₀ := orbit_shade_under hq hz hd hy h
  have h₁ := le_trans (Nat.mul_le_mul_left (orbitPrivateRest q z y) hm) h₀
  rw [Nat.mul_comm (orbitPrivateRest ..)] at h₁
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h₁) (by
    rw [←Nat.pow_succ]
    exact Nat.pow_lt_pow_right hx (by omega))

end A211384Rounding
#print axioms A211384Rounding.orbit_shade_under
#print axioms A211384Rounding.orbit_shade_quiet
