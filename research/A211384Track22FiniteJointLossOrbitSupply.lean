import A211384Track22FiniteJointLossOrbitCharge

/-!
# The eleven and thirteen charges have distant partners
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_hept_supply (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : 11≤r) (hj : r≤13) (hk : 31≤s) :
    jointHept z r*jointHept z s≤a (z-1)^2 := by
  let m := (2*s+10)/22*2+1
  have h₁ : 0<m ∧ ¬2∣m ∧ 2*s≤11*m ∧ 4*m+2<s := by
    have ho := odd_prime_not_even (joint_orbit_factor hs).prime (by omega)
    unfold m
    by_cases h₀ : 40≤s
    · omega
    interval_cases s <;> omega
  exact h.joint_hept_pair hc hn hr hs (by omega) (by omega) h₁.1 h₁.2.1
    (le_trans h₁.2.2.1 (by rw [Nat.mul_comm 11];exact Nat.mul_le_mul_left _ hi)) h₁.2.2.2

theorem Prior.joint_hept_supplement (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : 11≤r) (hj : r≤13) (hk : 23≤s) (hl : r=11 → s≠29) (hu : r=13 → 29≤s) :
    jointHept z r*jointHept z s≤a (z-1)^2 := by
  by_cases hh : 31≤s
  · exact h.joint_hept_supply hc hn hr hs hi hj hh
  have hr₀ := joint_orbit_primes (joint_orbit_factor hr).prime (by omega)
  have hs₀ := joint_orbit_primes (joint_orbit_factor hs).prime (by omega)
  exact h.joint_hept_pair hc hn hr hs (by omega) (by omega)
    (by decide : 0<5) (by decide) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_hept_supply
#print axioms A211384Rounding.Prior.joint_hept_supplement
