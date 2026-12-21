import A211384Track22FiniteOrbitPrivateCover

/-!
# Every eligible divisor is the lcm of its surviving large multiplier sites
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_private_dvd (hv : v∈orbitPrivate q z t b y) : v∣y :=
  (Nat.mem_divisors.mp (Finset.mem_filter.mp hv).1).1

theorem Peak.orbit_private_lcm (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hl : t*Nat.lcmUpto b^n≤a (z-1)^(i-2))
    (hd : 0<d) (he : z=d*y) (hg : 24*i*d≤q) (hn : y<2^n) :
    (orbitPrivate q z t b y).lcm id=y := by
  have hy := Nat.pos_of_mul_pos_left (show 0<d*y by omega)
  have h₀ : (orbitPrivate q z t b y).lcm id∣y := Finset.lcm_dvd fun _ hv=>orbit_private_dvd hv
  apply le_antisymm (Nat.le_of_dvd hy h₀)
  by_contra! hh'
  obtain ⟨_,hv,hv'⟩ := h.orbit_private_cover hz hs hf hh hi hp hq hw ht hl hd he hg hn h₀ hh'
  exact hv' (Finset.dvd_lcm (f:=id) hv)

theorem Peak.orbit_private_rate (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hl : t*Nat.lcmUpto b^n≤a (z-1)^(i-2))
    (hd : 0<d) (he : z=d*y) (hg : 24*i*d≤q) (hn : y<2^n) (hy : 1<y) :
    1+(if multiplier (q*y)≤b then 1 else 0)≤(orbitPrivate q z t b y).card := by
  obtain ⟨v,hv,_⟩ := h.orbit_private_cover hz hs hf hh hi hp hq hw ht hl hd he hg hn (one_dvd _) hy
  split
  · rename_i hm
    have h₁ := orbit_private_dvd hv
    have h₂ : v<y := by
      refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) h₁) ?_
      rintro rfl
      exact Nat.not_lt_of_ge hm (Finset.mem_filter.mp hv).2.1
    obtain ⟨w,hw',hw₀⟩ := h.orbit_private_cover hz hs hf hh hi hp hq hw ht hl hd he hg hn h₁ h₂
    have hh' := show w≠v from fun he=>hw₀ (dvd_of_eq he)
    rw [show 1+1=2 by decide,←Finset.card_pair hh']
    exact Finset.card_le_card (Finset.insert_subset hw' (Finset.singleton_subset_iff.mpr hv))
  exact Finset.card_pos.mpr ⟨v,hv⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_private_dvd
#print axioms A211384Rounding.Peak.orbit_private_lcm
#print axioms A211384Rounding.Peak.orbit_private_rate
