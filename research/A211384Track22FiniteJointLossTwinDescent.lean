import A211384Track22FiniteJointLossTwinRate

/-!
# An effective ten-prime test for descent in the binary branch
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_ten_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (ht : (requirement 2 q z).primeFactors.card≤2)
    (hv : z.primeFactors.card≤9 ∨ ¬RungPanel (5*(z/15)) 5 213 7 ∨
      (12≤jointStripBits (z/15) ∧ ¬JointTwinLines (z/15) (jointStripGoal (z/15)))) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  have hy := lt_of_lt_of_le hh (Nat.mul_le_mul_left _
    (corner_slot_limit h.pair.left.large h.pair.right.large (by omega : 0<z)))
  have hd : requirement 2 q z∣Q 2 z := by
    rw [need_eq (by decide) (Nat.zero_lt_of_lt h.pair.right.large) (by omega)]
    exact residual_dvd ..
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨h₁,h₂⟩ := h.joint_ten hz hs hf hh hc ho hd ht (by omega)
  rcases hv with hv|hv|⟨hl,hv⟩
  · omega
  · exact hv h₂
  exact hv (h.joint_twin_rate hz hs hf hh hc ho hd ht (by omega) hl)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_ten_descent
