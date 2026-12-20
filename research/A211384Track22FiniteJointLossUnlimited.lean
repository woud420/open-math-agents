import A211384Track22FiniteJointLossObstruction

/-!
# A uniform descent condition from two complementary prime supports and one higher power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_unlimited_uniform (k d u m : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c≤d*z^m →
      JointObstruction p q z k (jointMain z k) (jointOther z) c u 405504 := by
  obtain ⟨w₁,h₁⟩ := joint_scale_uniform k 1 hk (by decide)
  obtain ⟨w,hw⟩ := slot_root_power (d^32) ((m+u+u)*32)
  obtain ⟨a₀,ha₀⟩ : ∃ i : Nat,i=2^11 := ⟨_,rfl⟩
  refine ⟨w₁+w+27+(2^a₀)^2,?_⟩
  intro p q z c h hz hp hs hf hh ht hc
  have h₃ : 2^a₀≤Nat.sqrt z := Nat.le_sqrt.mpr (by rw [←Nat.pow_two];omega)
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) h₃
  have hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1 := by
    exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (by rw [←ha₀];exact h₂))
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  apply h.joint_unlimited (by omega) hs hf hh (h₁ _ _ _ (by omega) hp hp).maximal.2 hj ht
  have hv := hw _ z h.before (by omega) hn
  rw [Nat.pow_mul,←Nat.mul_pow,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at hv
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (z^u) (Nat.mul_le_mul_right (z^u) hc)) _)
  exact le_trans (by omega : (d*z^m*z^u*z^u)^32≤a (Nat.sqrt z)) (term_mono
    (by have := Nat.sqrt_lt_self h.base;omega))


theorem joint_unlimited_descent (k d u m : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) → 0<c → c≤d*z^m →
      ¬JointObstruction p q z k (jointMain z k) (jointOther z) c u 405504 →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := joint_unlimited_uniform k d u m hk
  refine ⟨w+27,?_⟩
  intro p q z c h hz hp hn hs hh hc ht he
  exact h.test_descent (by omega) hn fun hf=>he (hw _ _ _ _ h (by omega) hp hs hf hh hc ht)

end A211384Rounding
#print axioms A211384Rounding.joint_unlimited_uniform
#print axioms A211384Rounding.joint_unlimited_descent
