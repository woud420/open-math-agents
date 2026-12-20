import A211384Track22FiniteJointLossAxes

/-!
# A polynomial test for bounded multiplicities with unrestricted primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_levels_short (hz : 1<z) (hk : 0<k)
    (hc : ∀ r∈z.primeFactors,z.factorization r≤k) :
    jointStages p q z≤2*k*spanWidth z := by
  have hv := span_length_bound hz
  have h₁ := le_trans (span_length_count z) hv.2
  have h₂ : jointLength z≤k*(2*spanWidth z) := by
    rw [joint_length_sum]
    apply le_trans (Finset.sum_le_sum hc)
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ h₁
  have h₀ := Nat.le_mul_of_pos_left (2*spanWidth z) hk
  rw [Nat.mul_comm 2 k,Nat.mul_assoc]
  unfold jointStages jointLevels
  omega

theorem Peak.joint_scale_short (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<16*requirement p q z) (hm : 72≤jointBits z)
    (hk : 0<k) (hc : ∀ r∈z.primeFactors,z.factorization r≤k) :
    z<jointStepShare p q z^(26752*k) := by
  rw [show 26752*k=13376*(2*k) by ring]
  exact (h.joint_scale_all hz hs hf hh hm).2.2 _ (by omega) (joint_levels_short h.base hk hc)

theorem Peak.joint_overflow (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1) ∨
      (a z≤8*(a (z-1)-1) ∧ Q p z≠2*Q p (q*z))) :
    a (z-1)<16*requirement p q z := by
  rcases hh with h₁|⟨ha,he⟩
  · have := corner_slot_limit h.pair.left.large h.pair.right.large (Nat.zero_lt_of_lt h.base)
    omega
  exact (h.joint_half_price hz hs hf ha he).2.2

theorem joint_scales_descent (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hn : ¬Nat.Prime z)
    (hh : a (z-1)<2*(slots p q z+1) ∨
      (a z≤8*(a (z-1)-1) ∧ Q p z≠2*Q p (q*z)))
    (hm : 72≤jointBits z)
    (hy : jointStepShare p q z^(1408*jointBits z)≤z ∨
      jointStepShare p q z^(704*(jointStages p q z+4)*jointBits z)≤z^jointLog z ∨
      (∃ k,0<k ∧ (∀ r∈z.primeFactors,z.factorization r≤k) ∧
        jointStepShare p q z^(26752*k)≤z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  have hv := h.joint_overflow hz hs hf hh
  obtain ⟨h₁,h₂,_⟩ := h.joint_scale_all hz hs hf hv hm
  rcases hy with hy|hy|⟨k,hk,hc,hv'⟩
  · exact h₁.not_ge hy
  · exact h₂.not_ge hy
  exact (h.joint_scale_short hz hs hf hv hm hk hc).not_ge hv'

end A211384Rounding
#print axioms A211384Rounding.joint_levels_short
#print axioms A211384Rounding.Peak.joint_scale_short
#print axioms A211384Rounding.Peak.joint_overflow
#print axioms A211384Rounding.joint_scales_descent
