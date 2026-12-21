import A211384Track22FiniteGreedyOriginOrbitBound

/-!
# Every deletion has an exit into another with a large, canonically assigned prime component
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D f : Nat→Nat}

def originOrbitTicket (p z i j : Nat) (f : Nat→Nat) :=
  originOrbitPart f j (originOrbit (Nat.lcmUpto (originRateCut z)) p z i)

def OriginOrbitStep (D f : Nat→Nat) (p z i j : Nat) :=
  j∈originCaps p z ∧ j≠i ∧
  originWeight z (originRate z) (originRateCut z) j < originOrbitTicket p z i j f ∧
  originOrbitTicket p z i j f ∣ originOrbitQuot p i j^2 ∧
  originOrbitTicket p z i j f ∣ lossDiv p p j*originOrbitCost D p i j^2

theorem origin_orbit_weight (hz : 0<z) (hi : i∈primeRows z) :
    0<originWeight z (originRate z) (originRateCut z) i :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.zero_lt_of_lt
    ((prime_rows_iff hz).mp hi).2.large))

theorem Peak.origin_orbit_step (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hu : 72≤jointBits z)
    (hd : OriginStrip D (Nat.lcmUpto (originRateCut z))) (hm : OriginOrbitMap p z f)
    (hi : i∈originCaps p z) : ∃ j,OriginOrbitStep D f p z i j := by
  have hz' : 0<z := by omega
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hl : originCaps p z⊆primeRows z :=
    fun _ hj=>(prime_rows_iff hz').mpr ((origin_caps_iff hz').mp hj).1
  have hw : ∃ j∈originCaps p z,originWeight z (originRate z) (originRateCut z) j <
      originOrbitTicket p z i j f := by
    by_contra! hv
    have hm' := Finset.prod_le_prod' hv
    unfold originOrbitTicket at hm'
    rw [origin_orbit_part_mul (origin_orbit_pos hp' hz' _ _) (fun t=>(hm t).1)] at hm'
    exact (not_le_of_gt (h.origin_orbit_bound hz hn hs hf hh hu hi))
      (le_trans hm' (le_trans (Finset.prod_le_prod_of_subset_of_one_le' hl
        (fun _ hj _=>origin_orbit_weight hz' hj)) (origin_all_weight hz' _ _)))
  obtain ⟨j,hj,hr⟩ := hw
  have hq := (hm.dvd (Nat.lcmUpto_pos (originRateCut z)) hp' hz' hi hj).1
  refine ⟨j,hj,?_,hr,hq,hd.orbit_bill (Nat.lcmUpto_pos _) hp hz' hm hi hj⟩
  rintro rfl
  have hv := origin_orbit_weight hz' (hl hi)
  have hx := positive (Nat.mul_pos hp' ((origin_caps_iff hz').mp hi).1.1.1)
  rw [originOrbitQuot,residual,Nat.gcd_self,Nat.div_self hx,one_pow] at hq
  have hh' : originOrbitTicket p z j j f=1 := Nat.eq_one_of_dvd_one hq
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_weight
#print axioms A211384Rounding.Peak.origin_orbit_step
