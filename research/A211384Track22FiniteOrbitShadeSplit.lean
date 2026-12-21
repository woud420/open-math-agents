import A211384Track22FiniteOrbitShadeBound

/-!
# Separating the deletions that can pay for a repeated quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitShadeNear (q z y k : Nat) :=
  (orbitShade q z y).filter fun r=>z≤q^k*(y/r)

def orbitShadeFar (q z y k : Nat) :=
  (orbitShade q z y).filter fun r=>q^k*(y/r)<z

theorem orbit_shade_split (hq : 0<q) (hz : 0<z) (y k : Nat) :
    orbitPrivateRest q z y=orbitShadeCost q z y (orbitShadeNear q z y k)*
      orbitShadeCost q z y (orbitShadeFar q z y k) := by
  rw [orbit_shade_identity hq hz]
  unfold orbitShadeNear orbitShadeFar orbitShadeCost
  simpa only [not_le] using (Finset.prod_filter_mul_prod_filter_not
    (orbitShade q z y) (fun r=>z≤q^k*(y/r)) (fun r=>cofaceFree q z (y/r))).symm

theorem orbit_shade_near (hq : 0<q) (y k : Nat) :
    orbitShadeCost q z y (orbitShadeNear q z y k)≤a (z-1)^(orbitShadeNear q z y k).card := by
  rw [←Finset.prod_const]
  apply Finset.prod_le_prod'
  intro r hr
  obtain ⟨hr',hl⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr).1
  exact le_trans (Nat.le_of_dvd (positive (Nat.mul_pos hq (tie_mass_div hr').1)) (residual_dvd ..))
    (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.orbit_shade_split
#print axioms A211384Rounding.orbit_shade_near
