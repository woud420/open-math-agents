import A211384Track22FiniteOrbitPrivateDirect

/-!
# The exact multiplier forces two short primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_private_necessary (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hl : multiplier (q*y)*orbitPrivateRest q z y*a (z-1)<a (z-1)^(i-2)) :
    2≤(orbitPrivateShort q z y).card := by
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hy' := Nat.zero_lt_of_lt hy
  have ht := Nat.mul_pos (mul_pos_of_step (Nat.mul_pos hq' hy'))
    (orbit_private_rest hq' h.base y).1
  have h₀ := positive (show 0<z-1 by omega)
  have h₁ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h₀) hl
  have h₂ : 2≤ i := by
    by_contra! hn
    rw [show i-2=0 by omega,Nat.pow_zero] at h₁;omega
  have hd' : y∣z := ⟨d,he.trans (Nat.mul_comm ..)⟩
  have hx : ∀ x : Nat, CornerIndex y x → ∃ r∈orbitPrivateShort q z y,
      ¬cofaceFree q z (y/r)∣cofaceFree q z x := by
    intro x hx
    by_contra! hm
    exact h.orbit_fork_exclude hz hs hf hh hi hp hq hw hd he hg h₂ ht h₁.le
      hx.1 (orbit_fork_small hy' hx.2.2 hx.2.1) (orbit_private_direct h.pair.right hy hd' hm)
  obtain ⟨r,hr,_⟩ := hx 1 ⟨by decide,hy,one_dvd _⟩
  have hr' := (Finset.mem_filter.mp hr).1
  obtain ⟨s,hs',hn⟩ := hx (y/r) ⟨(tie_mass_div hr').1,(tie_mass_div hr').2,
    Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hr').2.1⟩
  have hh' : r≠s := by rintro rfl;exact hn (dvd_refl _)
  rw [←Finset.card_pair hh']
  exact Finset.card_le_card (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hs'))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_private_necessary
