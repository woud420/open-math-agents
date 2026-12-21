import A211384Track22FiniteOrbitPrivateRest

/-!
# Two prime deletions must stay above the base even with unrestricted quotient support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_private_bill (hq : 0<q) (hz : 1<z)
    (hl : a (z-1)^y.primeFactors.card*Nat.lcmUpto b^n<a (z-1)^(i-2)) :
    2≤ i ∧ 0<orbitPrivateRest q z y ∧
      orbitPrivateRest q z y*Nat.lcmUpto b^n<a (z-1)^(i-2) ∧
      (0<(orbitPrivateShort q z y).card →
        orbitPrivateRest q z y*Nat.lcmUpto b^n*a (z-1)<a (z-1)^(i-2)) := by
  obtain ⟨ht,ht'⟩ := orbit_private_rest hq hz y
  have hy := positive (by omega : 0<z-1)
  have h₀ := lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_trans ht'
    (Nat.pow_le_pow_right hy (Nat.sub_le _ _)))) hl
  have h₁ := Nat.mul_pos ht (Nat.pow_pos (n:=n) (Nat.lcmUpto_pos b))
  have hj : 2≤ i := by
    by_contra! hu
    rw [show i-2=0 by omega,Nat.pow_zero] at h₀
    omega
  refine ⟨hj,ht,h₀,?_⟩
  intro hk
  have h₂ := Finset.card_le_card (show orbitPrivateShort q z y⊆y.primeFactors from
    Finset.filter_subset _ _)
  rw [Nat.mul_right_comm]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ _) hl
  apply le_trans (Nat.mul_le_mul_right _ ht')
  rw [←Nat.pow_succ]
  exact Nat.pow_le_pow_right hy (by omega)

theorem Peak.orbit_private_minimum (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (_hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y) (hn : y<2^n)
    (hl : a (z-1)^y.primeFactors.card*Nat.lcmUpto b^n<a (z-1)^(i-2))
    (hm : multiplier (q*y)≤b) :
    2≤(orbitPrivateShort q z y).card := by
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨hi',ht,h₀,_⟩ := orbit_private_bill hq' h.base hl
  have h₁ := le_trans (Nat.mul_le_mul_right d (show 24*i≤300*i by omega)) hg
  obtain ⟨v,hv,_⟩ := h.orbit_private_cover hz hs hf hh hi' (by omega) (by omega) (by omega)
    ht h₀.le hd he h₁ hn (one_dvd _) hy
  obtain ⟨r,hr,_⟩ := orbit_private_short hq' hz' hy hm hv
  have hr' := (Finset.mem_filter.mp hr).1
  obtain ⟨w,hw',hw₀⟩ := h.orbit_private_cover hz hs hf hh hi' (by omega) (by omega) (by omega)
    ht h₀.le hd he h₁ hn (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hr').2.1) (tie_mass_div hr').2
  obtain ⟨s,hs',hs₀⟩ := orbit_private_short hq' hz' hy hm hw'
  have hne : r≠s := by rintro rfl;exact hw₀ hs₀
  rw [←Finset.card_pair hne]
  exact Finset.card_le_card (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hs'))

end A211384Rounding
#print axioms A211384Rounding.orbit_private_bill
#print axioms A211384Rounding.Peak.orbit_private_minimum
