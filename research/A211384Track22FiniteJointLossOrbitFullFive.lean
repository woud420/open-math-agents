import A211384Track22FiniteJointLossOrbitFullLarge

/-!
# The possible lower primes above five and the available shifts
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 900000 in
theorem JointFull.five (o : JointFull z 5 r s t u v w) :
    (r=7 ∨ r=11 ∨ r=13 ∨ 17≤r) ∧ (s=11 ∨ s=13 ∨ 17≤s) ∧
      (t=13 ∨ 17≤t) ∧ 17≤u ∧ 19≤v ∧ (w=23 ∨ w=29 ∨ 31≤w) ∧
      (13≤s → 19≤u ∧ 23≤v) ∧ (17≤s → 23≤u ∧ 29≤v ∧ 31≤w) ∧
      (17≤s → v<31 → s=17 ∧ t=19 ∧ u=23 ∧ v=29) ∧
      (11≤r → w<31 → r=11 ∧ s=13 ∧ t=17 ∧ u=19 ∧ v=23 ∧ w=29) := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have hr := joint_orbit_primes (joint_orbit_factor o.fr).prime (by omega)
  have hs := joint_orbit_primes (joint_orbit_factor o.fs).prime (by omega)
  have ht := joint_orbit_primes (joint_orbit_factor o.ft).prime (by omega)
  have hu := joint_orbit_primes (joint_orbit_factor o.fu).prime (by omega)
  have hv := joint_orbit_primes (joint_orbit_factor o.fv).prime (by omega)
  have hw := joint_orbit_primes (joint_orbit_factor o.fw).prime (by omega)
  omega

theorem joint_full_shift (hr : r∈z.primeFactors)
    (hi : r=11 ∨ 17≤r) : ∃ k, 0<k ∧ ¬2∣k ∧ 2*r≤5*k ∧ 2*k<r := by
  have h₁ := joint_orbit_primes (joint_orbit_factor hr).prime (by omega)
  have h₂ := odd_prime_not_even (joint_orbit_factor hr).prime (by omega)
  refine ⟨2*((r+2)/5)+1,?_⟩
  omega

end A211384Rounding
#print axioms A211384Rounding.JointFull.five
#print axioms A211384Rounding.joint_full_shift
