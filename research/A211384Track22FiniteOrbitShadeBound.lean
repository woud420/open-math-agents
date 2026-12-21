import A211384Track22FiniteOrbitShadeChoice

/-!
# An explicit size bound without assuming a bound on the number of primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_shade_size (h : OrbitShadeCluster q z y k) (he : z=d*y) (hd : 0<d)
    (hy : 0<y) : (q/d+1)^k≤y := by
  obtain ⟨S,hs,hk,_⟩ := h
  have ht : S⊆y.primeFactors := fun _ hr=>(Finset.mem_filter.mp (hs hr)).1
  have h₀ : (∏ r∈S,r)∣y :=
    Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ ht) (Nat.prod_primeFactors_dvd y)
  refine le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) hk) ?_
  rw [←Finset.prod_const]
  apply le_trans _ (Nat.le_of_dvd hy h₀)
  apply Finset.prod_le_prod'
  intro r hr
  obtain ⟨hr',hl⟩ := Finset.mem_filter.mp (hs hr)
  change q/d<r
  rw [Nat.div_lt_iff_lt_mul hd]
  apply Nat.lt_of_mul_lt_mul_right (a:=y/r)
  rw [Nat.mul_comm r d,Nat.mul_assoc,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr').2.1,←he]
  exact hl

theorem Peak.orbit_shade_bound (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hm : 2*a (q*y-1)<a (q*y)) (hj : 5≤ i)
    (hu : ¬OrbitPrivateShape q z y) : (q/d+1)^(i-3)≤y :=
  orbit_shade_size ((h.orbit_shade_jump hz hs hf hh hi hp hq hw
    hd he hg hy hm hj).resolve_left hu) he hd (Nat.zero_lt_of_lt hy)

theorem Peak.orbit_shade_earlier (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hm : 2*a (q*y-1)<a (q*y)) (hj : 5≤ i)
    (hu : ¬OrbitPrivateShape q z y) (hv : y<(q/d+1)^(i-3)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>Nat.not_lt_of_ge (h.orbit_shade_bound hz hs hf hh
    hi hp hq hw hd he hg hy hm hj hu) hv

end A211384Rounding
#print axioms A211384Rounding.orbit_shade_size
#print axioms A211384Rounding.Peak.orbit_shade_bound
#print axioms A211384Rounding.Peak.orbit_shade_earlier
