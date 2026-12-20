import A211384Track22FiniteJointLossBulk

/-!
# Descent from a common divisor test on the two sequences of greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_wide_precise (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<16*requirement p q z)
    (hg : JointScale p p z k b)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hc : 0<c) (ht : (c*z^u*z^u)^64≤a (z-1)) :
    JointPrecise p q z k b c u := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hr := requirement_pos hp hq hz'
  refine ⟨joint_surplus_pos hp hq hz',corner_restrict hr hr (Nat.dvd_refl _) ?_,
    h.joint_wide_plenty hz hs hf hh hg hj hc ht,fun _ _=>h.joint_wide_exact hz hs hf hg hc⟩
  unfold jointFund jointTax jointNewPay
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left ..) _) _) _) _

theorem joint_wide_precise_uniform (k d u m : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<16*requirement p q z → 0<c → c≤d*z^m →
      JointPrecise p q z k (jointMain z k) c u := by
  obtain ⟨w₁,h₁⟩ := joint_scale_uniform k 1 hk (by decide)
  obtain ⟨w,hw⟩ := slot_root_power (d^64) ((m+u+u)*64)
  obtain ⟨a₀,ha₀⟩ : ∃ i : Nat,i=2^11 := ⟨_,rfl⟩
  refine ⟨w₁+w+27+(2^a₀)^2,?_⟩
  intro p q z c h hz hp hs hf hh ht hc
  have h₃ : 2^a₀≤Nat.sqrt z := Nat.le_sqrt.mpr (by rw [←Nat.pow_two];omega)
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) h₃
  have hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1 := by
    exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (by rw [←ha₀];exact h₂))
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  have hv := hw _ z h.before (by omega) hn
  rw [Nat.pow_mul,←Nat.mul_pow,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at hv
  have he : (c*z^u*z^u)^64≤a (z-1) := by
    apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (z^u) (Nat.mul_le_mul_right (z^u) hc)) _)
    exact le_trans (by omega : (d*z^m*z^u*z^u)^64≤a (Nat.sqrt z)) (term_mono
      (by have := Nat.sqrt_lt_self h.base;omega))
  exact h.joint_wide_precise (by omega) hs hf hh (h₁ _ _ _ (by omega) hp hp).maximal.2 hj ht he

theorem joint_wide_links_uniform (k : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<16*requirement p q z →
      z^jointBits z<jointStepPart p q z^(675907584*k) ∧
      z<jointStepShare p q z^(675907584*k*jointBits z) := by
  obtain ⟨w,hw⟩ := joint_wide_precise_uniform k 1 0 0 hk
  obtain ⟨v,hv⟩ := joint_scale_uniform k 1 hk (by decide)
  refine ⟨w+v,?_⟩
  intro p q z h hz hp hs hf hh
  exact (hw _ _ _ 1 h (by omega) hp hs hf hh (by decide) (by simp)).full_scale h
    (hv _ _ _ (by omega) hp hp).1 hk

theorem joint_wide_links_descent (k : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 2*p+1≤2^k → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<16*requirement p q z →
      (jointStepPart p q z^(675907584*k)≤z^jointBits z ∨
        jointStepShare p q z^(675907584*k*jointBits z)≤z) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := joint_wide_links_uniform k hk
  refine ⟨w+27,?_⟩
  intro p q z h hz hp hn hs hh he
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨h₁,h₂⟩ := hw _ _ _ h (by omega) hp hs hf hh
  exact he.elim h₁.not_ge h₂.not_ge

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_wide_precise
#print axioms A211384Rounding.joint_wide_precise_uniform
#print axioms A211384Rounding.joint_wide_links_uniform
#print axioms A211384Rounding.joint_wide_links_descent
