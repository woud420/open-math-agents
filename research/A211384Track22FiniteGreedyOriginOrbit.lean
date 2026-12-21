import A211384Track22FiniteGreedyOriginOutsideDepth

/-!
# Exit charges at individual deletion pairs for a repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D : Nat→Nat}

def originOrbitSpan (b z : Nat) := b^(z.log2+1+2)
def originOrbit (b p z i : Nat) := residual (originOutsideLoss p z i)
  ((originOrbitSpan b z)^4)

def originOrbitBase (p i j : Nat) := (p*j).divisors \ (p*i).divisors

def originOrbitCost (D : Nat→Nat) (p i j : Nat) :=
  ∏ u∈originOrbitBase p i j,∏ v∈originOutsideTop p i,Nat.gcd (D u) (D v)

def originOrbitQuot (p i j : Nat) := residual (a (p*j)) (a (p*i))

def originOrbitMeet (p i j : Nat) := Nat.gcd (originOrbitQuot p i j) (Q p (p*i))

theorem origin_orbit_base (hi : j≠i) (hj : j∈originCaps p z)
    (hu : u∈originOrbitBase p i j) : u∈originOutsideBase p z i :=
  Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨hi,hj⟩,hu⟩

theorem OriginStrip.orbit_quot (h : OriginStrip D b) (hp : IsPrime p)
    (hi : 0< i) (hj : CornerIndex z j) :
    originOrbitQuot p i j ∣ (∏ u∈originOrbitBase p i j,D u)*originOrbitSpan b z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hx := Nat.mul_pos hp' hj.1
  have hy := Nat.mul_pos hp' hi
  have ht : (p*j).divisors \ (Nat.gcd (p*j) (p*i)).divisors⊆originOrbitBase p i j := by
    intro u hu
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨hu,fun hv=>hn (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hu).1 (Nat.mem_divisors.mp hv).1,
        (Nat.gcd_pos_of_pos_left _ hx).ne'⟩)⟩
  rw [originOrbitQuot,residual_spec (positive hx)]
  apply Nat.dvd_trans (h.depth_one hp _ hj.1)
  rw [Nat.mul_right_comm]
  apply Nat.mul_dvd_mul
  · apply Nat.dvd_trans (origin_branch_interval D hx (Nat.gcd_dvd_left ..))
    exact Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ ht)
      (Nat.dvd_trans (origin_branch_divides hy (Nat.gcd_dvd_right ..) D) (h.bounds hy).1)
  exact pow_dvd_pow _ (by
    have := tie_log_drop hj.1 hj.2.1 hj.2.2
    omega)

theorem OriginStrip.orbit_top (h : OriginStrip D b) (hp : IsPrime p)
    (hi : CornerIndex z i) :
    Q p (p*i) ∣ (∏ v∈originOutsideTop p i,D v)*originOrbitSpan b z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hx := Nat.mul_pos (Nat.mul_pos hp' hp') hi.1
  have hy := Nat.mul_pos hp' hi.1
  apply Nat.dvd_of_mul_dvd_mul_right (positive hy)
  rw [quot,←Nat.mul_assoc p,Nat.mul_right_comm _ (originOrbitSpan ..)]
  apply Nat.dvd_trans (h.depth_two hp _ hi.1)
  apply Nat.mul_dvd_mul
  · have hd : p*i∣p*p*i := by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..
    exact Nat.dvd_trans (origin_branch_interval D hx hd)
      (Nat.mul_dvd_mul_left _ (h.bounds hy).1)
  exact pow_dvd_pow _ (by
    have := tie_log_drop hi.1 hi.2.1 hi.2.2
    omega)

theorem OriginStrip.orbit_meet (h : OriginStrip D b) (hp : IsPrime p)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    originOrbitMeet p i j ∣ originOrbitCost D p i j * (originOrbitSpan b z)^2 := by
  rw [pow_two]
  apply Nat.dvd_trans (origin_outside_gcd
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) (h.orbit_quot hp hi.1 hj))
    (Nat.dvd_trans (Nat.gcd_dvd_right ..) (h.orbit_top hp hi)))
  apply Nat.mul_dvd_mul_right
  rw [Nat.gcd_comm]
  apply Nat.dvd_trans (origin_gcd_prod _ _ _)
  apply Finset.prod_dvd_prod_of_dvd
  intro u _
  rw [Nat.gcd_comm]
  exact origin_gcd_prod _ _ _

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_base
#print axioms A211384Rounding.OriginStrip.orbit_quot
#print axioms A211384Rounding.OriginStrip.orbit_top
#print axioms A211384Rounding.OriginStrip.orbit_meet
