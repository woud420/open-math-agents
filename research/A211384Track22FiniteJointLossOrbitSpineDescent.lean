import A211384Track22FiniteJointLossOrbitSpine

/-!
# Descent outside the one-prime family at every sufficiently large opposite prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_orbit_uniform_descent :
    ∃ m, 0<m ∧ ∀ q z p r, m≤q → ¬2∣z → IsPrime p → IsPrime r → p≠r →
      p^m∣z → r^m∣z → z.primeFactors.card≤6 → Peak 2 q z → 27≤z → ¬Nat.Prime z →
      (test 2 q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots 2 q z+1) →
      FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  obtain ⟨m,hm,h₀⟩ := joint_orbit_uniform
  refine ⟨m,hm,?_⟩
  intro q z p r hq ho hp hr hn hd he hl h hz hc hs hh
  exact h.test_descent (by omega) hc fun hf=>by
    have := h₀ q z p r hq ho hp hr hn hd he h hz hs hf hh
    omega

theorem joint_orbit_spine_descent :
    ∃ m b, ∀ q z, m≤q → ¬2∣z → z.primeFactors.card≤6 → ¬JointOrbitSpine b z →
      Peak 2 q z → 27≤z → ¬Nat.Prime z → (test 2 q z).oneSided (a (z-1)+2) →
      a (z-1)<2*(slots 2 q z+1) → FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  obtain ⟨m,b,h₀⟩ := joint_orbit_spine
  refine ⟨m,b,?_⟩
  intro q z hq ho hl he h hz hc hs hh
  exact h.test_descent (by omega) hc fun hf=>he (h₀ q z hq ho hl h hz hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_uniform_descent
#print axioms A211384Rounding.joint_orbit_spine_descent
