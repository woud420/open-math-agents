import A211384Track22FiniteJointLossAmplified

/-!
# A test involving only the gcd of earlier multipliers, the top multiplier and the actual loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointPrecise.full_scale (he : JointPrecise p q z k b c u)
    (h : Peak p q z) (hh : 72≤jointBits z) (hk : 0<k) :
    z^jointBits z<jointStepPart p q z^(675907584*k) ∧
    z<jointStepShare p q z^(675907584*k*jointBits z) := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  have hx := joint_limit_le h.base hh hk
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  constructor
  · apply h.before.joint_power_scale h.base hn hh (he.full_left hp) (by omega)
    apply le_trans _ (le_trans (Nat.mul_le_mul_left 67584 hx) _)
    · rw [show 704*jointBits z*((4*(jointLimit z k+1)+8)*8)*jointBits z =
          22528*(jointLimit z k+1+2)*jointBits z^2 by ring]
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_eq (by ring)
  conv => lhs;rw [←Nat.pow_one z]
  have hl := (joint_bits_lower h.base (by omega)).1
  have hv := (joint_bits_lower h.base (by omega)).2.2.1
  have ha := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le_trans (Nat.log2_self_le h.base.ne_zero) hv)
  apply h.before.joint_power_scale h.base hn hh (he.full_shared hp)
    (Nat.mul_pos (by omega) (by omega))
  have h₁ := le_trans (Nat.le_mul_of_pos_right (jointLimit z k+1) (Nat.pow_pos
    (by omega : 0<jointBits z))) hx
  have h₂ := Nat.le_mul_of_pos_left (jointLog z) hk
  have h₃ : jointLimit z k+1+z.log2+2≤30003*(k*jointLog z) := by
    rw [Nat.mul_assoc] at h₁
    omega
  apply le_trans _ (le_trans (Nat.mul_le_mul_right (jointBits z)
    (Nat.mul_le_mul_left 22528 h₃)) _)
  · exact Nat.le_of_eq (by ring)
  exact Nat.le_of_eq (by ring)



theorem joint_links_uniform (k : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) →
      z^jointBits z<jointStepPart p q z^(675907584*k) ∧
      z<jointStepShare p q z^(675907584*k*jointBits z) := by
  obtain ⟨w,hw⟩ := joint_precise_uniform k 1 0 0 hk
  obtain ⟨v,hv⟩ := joint_scale_uniform k 1 hk (by decide)
  refine ⟨w+v,?_⟩
  intro p q z h hz hp hs hf hh
  exact (hw _ _ _ 1 h (by omega) hp hs hf hh (by decide) (by simp)).full_scale h
    (hv _ _ _ (by omega) hp hp).1 hk

theorem joint_links_descent (k : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 2*p+1≤2^k → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) →
      (jointStepPart p q z^(675907584*k)≤z^jointBits z ∨
        jointStepShare p q z^(675907584*k*jointBits z)≤z) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := joint_links_uniform k hk
  refine ⟨w+27,?_⟩
  intro p q z h hz hp hn hs hh he
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨h₁,h₂⟩ := hw _ _ _ h (by omega) hp hs hf hh
  exact he.elim h₁.not_ge h₂.not_ge

end A211384Rounding
#print axioms A211384Rounding.JointPrecise.full_scale
#print axioms A211384Rounding.joint_links_uniform
#print axioms A211384Rounding.joint_links_descent
