import A211384Track22FiniteJointLossOrbitFull

/-!
# Descent outside the finite supports
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_orbit_finite (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card≤6) : JointOrbitFinite z := by
  obtain ⟨p,r,s,t,u,v,o⟩ := h.joint_orbit hz hs hf hh ho hl
  exact ⟨p,r,s,t,u,v,o,h.joint_orbit_full hz hs hf hh o⟩

theorem JointOrbitFinite.small (h : JointOrbitFinite z) (hd : d∈z.primeFactors) : d<63504 := by
  obtain ⟨p,r,s,t,u,v,o,hp,_,hv⟩ := h
  have hb := Nat.pow_le_pow_left (by omega : p≤126) 2
  rw [o.hset] at hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  have := o.hr
  have := o.hs
  have := o.ht
  have := o.hu
  have := o.hv
  omega

theorem Peak.joint_orbit_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hl : z.primeFactors.card≤6) (he : ¬JointOrbitFinite z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc fun hf=>he (h.joint_orbit_finite hz hs hf hh ho hl)

theorem Peak.joint_orbit_large_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hl : z.primeFactors.card≤6) (hd : d∈z.primeFactors) (hh' : 63504≤d) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.joint_orbit_descent hz hc hs hh ho hl fun he=>Nat.not_lt_of_ge hh' (he.small hd)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_orbit_finite
#print axioms A211384Rounding.JointOrbitFinite.small
#print axioms A211384Rounding.Peak.joint_orbit_descent
#print axioms A211384Rounding.Peak.joint_orbit_large_descent
