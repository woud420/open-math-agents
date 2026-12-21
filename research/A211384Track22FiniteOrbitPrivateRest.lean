import A211384Track22FiniteOrbitPrivatePrimes

/-!
# Removing every prime deletion that falls below the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitPrivateShort (q z y : Nat) :=
  y.primeFactors.filter fun r=>z<q*(y/r)

def orbitPrivateRest (q z y : Nat) :=
  ∏ r∈y.primeFactors \ orbitPrivateShort q z y,cofaceFree q z (y/r)

theorem orbit_private_rest (hq : 0<q) (hz : 1<z) (y : Nat) :
    0<orbitPrivateRest q z y ∧ orbitPrivateRest q z y≤
      a (z-1)^(y.primeFactors.card-(orbitPrivateShort q z y).card) := by
  have hv := positive (show 0<z-1 by omega)
  unfold orbitPrivateRest
  constructor
  · exact Finset.prod_pos fun r hr=>coface_free_pos hq (tie_mass_div (Finset.mem_sdiff.mp hr).1).1
  have h₀ : orbitPrivateShort q z y⊆y.primeFactors := Finset.filter_subset _ _
  rw [←Finset.card_sdiff_of_subset h₀,←Finset.prod_const]
  apply Finset.prod_le_prod'
  intro r hr
  obtain ⟨hr',hn⟩ := Finset.mem_sdiff.mp hr
  have h₁ : q*(y/r)≤z := le_of_not_gt fun h=>hn (Finset.mem_filter.mpr ⟨hr',h⟩)
  rcases eq_or_lt_of_le h₁ with he|hl
  · rw [cofaceFree,he,rise_unit (positive (by omega)) (Nat.dvd_refl _)]
    exact hv
  exact le_trans (Nat.le_of_dvd (positive (Nat.mul_pos hq (tie_mass_div hr').1)) (residual_dvd ..))
    (term_mono (by omega))

theorem orbit_private_short (hq : 0<q) (_hz : 0<z) (hy : 1<y)
    (hm : multiplier (q*y)≤b)
    (hv : v∈orbitPrivate q z (orbitPrivateRest q z y) b y) :
    ∃ r∈orbitPrivateShort q z y,v∣y/r := by
  obtain ⟨r,hr,hd⟩ := orbit_private_front hy hm hv
  refine ⟨r,?_,hd⟩
  by_contra hn
  have h₀ := Nat.pos_of_dvd_of_pos hd (tie_mass_div hr).1
  have h₁ : cofaceFree q z v∣orbitPrivateRest q z y :=
    dvd_trans (orbit_code_nested hq h₀ (tie_mass_div hr).1 hd)
      (Finset.dvd_prod_of_mem (fun u=>cofaceFree q z (y/u)) (Finset.mem_sdiff.mpr ⟨hr,hn⟩))
  exact (Finset.mem_filter.mp hv).2.2 ((residual_spec (positive (Nat.mul_pos hq h₀))).mp h₁)

end A211384Rounding
#print axioms A211384Rounding.orbit_private_rest
#print axioms A211384Rounding.orbit_private_short
