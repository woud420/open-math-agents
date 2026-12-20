import A211384Track22FiniteJointLossDistance

/-!
# A paired greedy multiplier test at every inexact near halving
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_half_price (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (ha : a z≤8*(a (z-1)-1)) (he : Q p z≠2*Q p (q*z)) :
    multiplier (p*q*z)=1 ∧ requirement p q z=lossDiv p q z ∧
    a (z-1)<16*requirement p q z := by
  have hh := (h.near_half hz hs hf).resolve_right ha.not_gt
  have hr : lossDiv p q z=requirement p q z := by
    rw [need_greedy (Nat.zero_lt_of_lt h.pair.left.large)
      (Nat.zero_lt_of_lt h.pair.right.large) (by omega),hh.2.1]
    simp [residual]
  have hy := hh.price (b:=3) (by omega) he
  exact ⟨hh.2.1,hr.symm,by omega⟩

theorem joint_half_precise_uniform (k d u m : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a z≤8*(a (z-1)-1) → Q p z≠2*Q p (q*z) → 0<c → c≤d*z^m →
      JointPrecise p q z k (jointMain z k) c u := by
  obtain ⟨w,hw⟩ := joint_wide_precise_uniform k d u m hk
  refine ⟨w+27,?_⟩
  intro p q z c h hz hp hs hf ha he hc ht
  exact hw _ _ _ _ h (by omega) hp hs hf (h.joint_half_price (by omega) hs hf ha he).2.2 hc ht

theorem joint_half_links_uniform (k : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a z≤8*(a (z-1)-1) → Q p z≠2*Q p (q*z) →
      z^jointBits z<(Nat.gcd (jointStepLcm p z) (lossDiv p q z))^(675907584*k) ∧
      z<(Nat.gcd (jointBoth p q z) (lossDiv p q z))^(675907584*k*jointBits z) := by
  obtain ⟨w,hw⟩ := joint_wide_links_uniform k hk
  refine ⟨w+27,?_⟩
  intro p q z h hz hp hs hf ha he
  obtain ⟨hm,hr,hy⟩ := h.joint_half_price (by omega) hs hf ha he
  have hv := hw _ _ _ h (by omega) hp hs hf hy
  simpa [jointStepPart,jointStepShare,hr,hm] using hv

theorem joint_half_links_descent (k : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 2*p+1≤2^k → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a z≤8*(a (z-1)-1) → Q p z≠2*Q p (q*z) →
      ((Nat.gcd (jointStepLcm p z) (lossDiv p q z))^(675907584*k)≤z^jointBits z ∨
       (Nat.gcd (jointBoth p q z) (lossDiv p q z))^(675907584*k*jointBits z)≤z) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := joint_half_links_uniform k hk
  refine ⟨w+27,?_⟩
  intro p q z h hz hp hn hs ha he hy
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨h₁,h₂⟩ := hw _ _ _ h (by omega) hp hs hf ha he
  exact hy.elim h₁.not_ge h₂.not_ge

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_half_price
#print axioms A211384Rounding.joint_half_precise_uniform
#print axioms A211384Rounding.joint_half_links_uniform
#print axioms A211384Rounding.joint_half_links_descent
