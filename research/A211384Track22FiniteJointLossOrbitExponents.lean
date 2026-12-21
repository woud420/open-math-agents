import A211384Track22FiniteJointLossOrbitLaunch

/-!
# Two unbounded exponents force a cycle for every sufficiently large opposite prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_orbit_close_cycle (hp : IsPrime p) (hr : IsPrime r) (he : p≠r)
    (hi : 0< i) (hj : 0<j) (hh : p^i<r^j) (hl : 100*r^j≤101*p^i) :
    ∃ m, ∀ q z, m≤q → ¬2∣z → p^m∣z → r^m∣z → JointOrbitCycle q z := by
  have hp' := hp.large
  have hr' := hr.large
  have hp₀ := Nat.one_lt_pow (by omega : i≠0) hp'
  have hr₀ := Nat.one_lt_pow (by omega : j≠0) hr'
  obtain ⟨k,hk,h₁,h₂⟩ := joint_orbit_inflate (by omega : 0<p^i) hh hl
  let m := i*k*6+j*k*6+3*(((r^j)^k)^6*((r^j)^k)^6)
  refine ⟨m,?_⟩
  intro q z hq ho h₃ h₄
  apply joint_orbit_launch (Nat.one_lt_pow (by omega : k≠0) hp₀)
    (Nat.one_lt_pow (by omega : k≠0) hr₀) h₁ h₂ ho
  · rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
    have h₅ := (Nat.coprime_primes (prime_iff.mp hp) (prime_iff.mp hr)).mpr he
    exact (h₅.pow _ _).mul_dvd_of_dvd_of_dvd
      (dvd_trans (pow_dvd_pow p (by rw [←Nat.mul_assoc];unfold m;omega)) h₃)
      (dvd_trans (pow_dvd_pow r (by rw [←Nat.mul_assoc];unfold m;omega)) h₄)
  exact le_trans (by unfold m;omega) hq

theorem joint_orbit_two_exponents (hp : IsPrime p) (hr : IsPrime r) (he : p≠r) :
    ∃ m, ∀ q z, m≤q → ¬2∣z → p^m∣z → r^m∣z → JointOrbitCycle q z := by
  obtain ⟨i,j,hi,hj,⟨hh,hl⟩|⟨hh,hl⟩⟩ := joint_orbit_close hp hr he
  · obtain ⟨m,hm⟩ := joint_orbit_close_cycle hr hp he.symm hj hi hh hl
    exact ⟨m,fun q z hq ho hu hv=>hm q z hq ho hv hu⟩
  exact joint_orbit_close_cycle hp hr he hi hj hh hl

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_close_cycle
#print axioms A211384Rounding.joint_orbit_two_exponents
