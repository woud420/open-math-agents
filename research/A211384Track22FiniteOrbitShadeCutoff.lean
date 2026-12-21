import A211384Track22FiniteOrbitShadeFinal
import A211384Track22OrbitShadeDepth

/-!
# An explicit lower bound on the number of prime factors in a fixed range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_shade_near_count (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hc : ¬Nat.Prime y) (hk : 2≤k)
    (hm : multiplier (q*y)=1) (ho : ¬OrbitPrivateShape q z y)
    (hj : 5≤ i)
    (hv : y<(q^k/d+1)^k) :
    i-3≤(orbitShadeNear q z y k).card := by
  by_contra! hl
  obtain ⟨h₀,h₁,_⟩ := orbit_shade_depth hj hk hl
  have ha := h.orbit_shade_reset_bound hz hs hf hh hi hp hq hw hd he hg hy hc
    (by omega : 0<k) hm ho h₀
  have ht := Nat.pow_le_pow_right (Nat.succ_pos (q^k/d)) h₁
  exact Nat.not_lt_of_ge (le_trans ht (le_trans (Nat.le_mul_of_pos_left _
    (Nat.pow_pos (Nat.succ_pos _))) ha)) hv

theorem Peak.orbit_shade_near_shape (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hc : ¬Nat.Prime y) (hk : 2≤k)
    (hm : multiplier (q*y)=1) (ho : ¬OrbitPrivateShape q z y)
    (hj : 5≤ i)
    (hv : y<q^(k*(k-1))) :
    ∃ S⊆y.primeFactors,i-3≤S.card ∧ ∀ r∈S,q<d*r ∧ d*r≤q^k := by
  have h₁ := Nat.le_mul_of_pos_left d (show 0<300*i by omega)
  have h₂ := h.orbit_shade_near_count hz hs hf hh hi hp hq hw hd he hg hy hc hk hm ho hj
    (orbit_shade_cutoff hd (by omega) hk hv)
  let S := orbitShadeNear q z y k
  have h₃ (r : Nat) (hr : r∈S) := Finset.mem_filter.mp hr
  refine ⟨S,fun _ hr=>(Finset.mem_filter.mp (h₃ _ hr).1).1,h₂,?_⟩
  intro r hr
  obtain ⟨hr',ha⟩ := h₃ r hr
  obtain ⟨hr₀,hb⟩ := Finset.mem_filter.mp hr'
  have ht : d*r*(y/r)=z := by
    rw [Nat.mul_assoc,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr₀).2.1,←he]
  exact ⟨Nat.lt_of_mul_lt_mul_right (hb.trans_eq ht.symm),
    Nat.le_of_mul_le_mul_right (ht.trans_le ha) (tie_mass_div hr₀).1⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_shade_near_count
#print axioms A211384Rounding.Peak.orbit_shade_near_shape
