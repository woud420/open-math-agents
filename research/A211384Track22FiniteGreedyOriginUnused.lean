import A211384Track22FiniteGreedyOriginAlternatives

/-!
# Bounding unused slots instead of bounding the top greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_room_eventual (b d m u : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q z, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → originRoom p q z≤u*z^m →
      OriginPowerAt p q z b (originPaid p q z) d (fun w=>w∣lossDiv p q z) := by
  obtain ⟨w,hw⟩ := slot_root_power (u^4) ((m+d+d+20*b)*4)
  let e := 2^(2^11)
  refine ⟨max (w+27) (e*e),?_⟩
  intro p q z h hz hs hf hh ht
  have hl := Nat.le_sqrt.mpr (show e*e≤z by omega)
  have hg : 2^11≤Nat.log 2 (Nat.sqrt z) := Nat.le_log_of_pow_le (by decide) hl
  have hj : 11≤Nat.log 2 (Nat.log 2 (Nat.sqrt z)) := Nat.le_log_of_pow_le (by decide) hg
  apply h.origin_true
  apply h.origin_unused (by omega) hs hf hh (by omega) hb
  have hv := hw _ z h.before (by omega) (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)))
  rw [Nat.pow_mul,←Nat.mul_pow] at hv
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (joint_bill_le (by omega) ht) _))
  exact le_trans hv (term_mono (by have := Nat.sqrt_lt_self h.base;omega))

theorem origin_room_descent (b d m u : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → originRoom p q z≤u*z^m →
      ¬OriginPowerAt p q z b (originPaid p q z) d (fun w=>w∣lossDiv p q z) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := origin_room_eventual b d m u hb
  exact ⟨w+26,fun p q z h hz hc hs hh ht he=>h.test_descent (by omega) hc
    (fun hf=>he (hw p q z h (by omega) hs hf hh ht))⟩

end A211384Rounding
#print axioms A211384Rounding.origin_room_eventual
#print axioms A211384Rounding.origin_room_descent
