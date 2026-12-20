import A211384Track22FiniteJointLossEnvelope

/-!
# One unrestricted side with the complete set of simultaneous exceptional deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointMain (z k : Nat) := (jointLog z*jointBits z)/(200000000*k)

theorem JointScale.maximal (h : JointScale p p z k b) :
    b≤jointMain z k ∧ JointScale p p z k (jointMain z k) := by
  obtain ⟨hh,h₁,h₂,hk,h₃,h₄,h₅⟩ := h
  have he : b≤jointMain z k := (Nat.le_div_iff_mul_le (by omega : 0<200000000*k)).mpr
    (by rwa [Nat.mul_comm])
  refine ⟨he,hh,h₁,h₂,hk,h₃,?_,le_trans h₅ he⟩
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self ..

theorem Peak.joint_envelope (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p p z k b) (hc : 0<c) (ht : jointTax p q z c u v^4≤a (z-1)) :
    JointEnvelope p q z k b (jointOther z) c u v := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  obtain ⟨hw,hu⟩ := joint_other h.base hg.1
  exact JointDual.envelope hp hq (h.joint_free hz hs hf hh hg hw (joint_tax_pos hp hq hc) ht hu)

theorem joint_envelope_uniform (k d u m : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c≤d*z^m →
      JointEnvelope p q z k (jointMain z k) (jointOther z) c u 405504 := by
  obtain ⟨w₁,h₁⟩ := joint_scale_uniform k 1 hk (by decide)
  obtain ⟨w₂,h₂⟩ := joint_tax_uniform d u m
  refine ⟨w₁+w₂+27,?_⟩
  intro p q z c h hz hp hs hf hh hc ht
  exact h.joint_envelope (by omega) hs hf hh (h₁ _ _ _ (by omega) hp hp).maximal.2 hc
    (h₂ _ _ _ _ h (by omega) ht)

theorem joint_envelope_descent (k d u m : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) → 0<c → c≤d*z^m →
      ¬JointEnvelope p q z k (jointMain z k) (jointOther z) c u 405504 →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := joint_envelope_uniform k d u m hk
  refine ⟨w+27,?_⟩
  intro p q z c h hz hp hn hs hh hc ht he
  exact h.test_descent (by omega) hn fun hf=>he (hw _ _ _ _ h (by omega) hp hs hf hh hc ht)

end A211384Rounding
#print axioms A211384Rounding.JointScale.maximal
#print axioms A211384Rounding.Peak.joint_envelope
#print axioms A211384Rounding.joint_envelope_uniform
#print axioms A211384Rounding.joint_envelope_descent
