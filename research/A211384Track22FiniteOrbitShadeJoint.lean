import A211384Track22FiniteOrbitShadeGroup

/-!
# Keeping the product contributions from both ranges of primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_shade_large (he : z=d*y) (hd : 0<d) (hr : r∈y.primeFactors)
    (hl : q*(y/r)<z) : q/d+1≤r := by
  change q/d<r
  rw [Nat.div_lt_iff_lt_mul hd]
  apply Nat.lt_of_mul_lt_mul_right (a:=y/r)
  rw [Nat.mul_comm r d,Nat.mul_assoc,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1,←he]
  exact hl

theorem orbit_shade_joint (h : OrbitShadeFarGroup q z y k m)
    (he : z=d*y) (hd : 0<d) (hy : 0<y) :
    (q/d+1)^(orbitShadeNear q z y k).card*(q^k/d+1)^m≤y := by
  obtain ⟨S,hs,hk,_⟩ := h
  let T := orbitShadeNear q z y k
  have hs' (r : Nat) (hr : r∈S) := Finset.mem_filter.mp (hs hr)
  have ht' (r : Nat) (hr : r∈T) := Finset.mem_filter.mp hr
  have ha : T∪S⊆y.primeFactors := by
    intro r hr
    rcases Finset.mem_union.mp hr with hh|hh
    · exact (Finset.mem_filter.mp (ht' r hh).1).1
    exact (Finset.mem_filter.mp (hs' r hh).1).1
  have hb : Disjoint T S := Finset.disjoint_left.mpr fun r ht hh=>
    Nat.not_lt_of_ge (ht' r ht).2 (hs' r hh).2
  have h₀ : (∏ r∈T∪S,r)∣y :=
    Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ ha) (Nat.prod_primeFactors_dvd y)
  rw [Finset.prod_union hb] at h₀
  apply le_trans _ (Nat.le_of_dvd hy h₀)
  apply Nat.mul_le_mul
  · rw [←Finset.prod_const]
    apply Finset.prod_le_prod'
    intro r hr
    obtain ⟨hr',hl⟩ := Finset.mem_filter.mp (ht' r hr).1
    exact orbit_shade_large he hd hr' hl
  refine le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) hk) ?_
  rw [←Finset.prod_const]
  exact Finset.prod_le_prod' fun r hr=>orbit_shade_large he hd
    (Finset.mem_filter.mp (hs' r hr).1).1 (hs' r hr).2

end A211384Rounding
#print axioms A211384Rounding.orbit_shade_large
#print axioms A211384Rounding.orbit_shade_joint
