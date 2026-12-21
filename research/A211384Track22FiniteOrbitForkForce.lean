import A211384Track22FiniteOrbitForkSites

/-!
# At any eligible row a small multiplier requires two large earlier ones
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_fork_proper (hq : 0<q) (hu : Nat.Prime u) (hy : 1<y)
    (hm : multiplier (q*y)≤b) (hx : x∣y)
    (he : x=1 ∨ x∈orbitCodeSites q z b u) : CornerIndex y x := by
  have hy' := Nat.zero_lt_of_lt hy
  have hx' := Nat.pos_of_dvd_of_pos hx hy'
  refine ⟨hx',lt_of_le_of_ne (Nat.le_of_dvd hy' hx) ?_,hx⟩
  rintro rfl
  exact Nat.not_lt_of_ge hm (orbit_code_site hq hu hx' (he.resolve_left (by omega))).2.2.2

theorem Peak.orbit_fork_force (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*orbitCodeLoss z b*a (z-1)<a (z-1)^(i-2))
    (hc : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hm : multiplier (q*y)≤b) : ∃ r s,OrbitForkPair q z y b r s := by
  obtain ⟨u,v,_,_,hu,hv,_,huv,_⟩ := h.orbit_code_actual hz hs hf hh hi hp hq hw ht hl hc
  have hz' := Nat.zero_lt_of_lt h.base
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have ht' := Nat.mul_pos ht (orbit_code_loss z b)
  obtain ⟨x,w,hx,hw',hx₀,hw₀,ha⟩ := orbit_code_pair h.pair.right hz' b
    (Nat.zero_lt_of_lt hy) (show y∣z from ⟨d,he.trans (Nat.mul_comm ..)⟩) ht
    (Finset.subset_of_eq huv)
  have hx' := orbit_fork_proper hq' hu hy hm hx hx₀
  have hw₁ := orbit_fork_proper hq' hv hy hm hw' hw₀
  rcases le_total (y/x) (y/w) with ho|ho
  · exact ⟨_,_,h.orbit_fork_sites hz hs hf hh hi hp hq hw hd he hg ht' hl hu hv
      hx' hw₁ hx₀ hw₀ ha ho⟩
  rw [Nat.lcm_comm] at ha
  exact ⟨_,_,h.orbit_fork_sites hz hs hf hh hi hp hq hw hd he hg ht' hl hv hu
    hw₁ hx' hw₀ hx₀ ha ho⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_fork_proper
#print axioms A211384Rounding.Peak.orbit_fork_force
