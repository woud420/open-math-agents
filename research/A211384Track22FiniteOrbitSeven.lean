import A211384Track22FiniteOrbitUniform
import A211384Track22FiniteJointLossOrbitComplete

/-!
# Bounding repeated divisors with seven prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option exponentiation.threshold 10000 in
theorem Peak.orbit_seven (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (he : ∀ r∈z.primeFactors,7≤r) (hl : z.primeFactors.card=7)
    (hs' : 2≤s) (hq : orbitLimit s≤q) : ¬orbitLimit s∣z := by
  have ho : ¬2∣z := by
    intro hd
    have := he 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,by omega⟩)
    omega
  have h₁ := h.joint_hept_complete hz hs hf hh he hl
  have h₂ := positive (Nat.sqrt_pos.mpr (by omega : 1≤z))
  have h₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h₂) h₁
  intro hd
  have h₄ := h.orbit_lower hz hs hf hh ho (Nat.pow_le_pow_left hs' 1300) hq hd
  exact orbit_power_clash (positive (by omega)) h₄ h₃.le

theorem Peak.orbit_seven_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (he : ∀ r∈z.primeFactors,7≤r) (hl : z.primeFactors.card=7)
    (hs' : 2≤s) (hq : orbitLimit s≤q) (hd : orbitLimit s∣z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc fun hf=>h.orbit_seven hz hs hf hh he hl hs' hq hd

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_seven
#print axioms A211384Rounding.Peak.orbit_seven_descent
