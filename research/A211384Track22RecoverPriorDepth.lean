import A211384Track22RecoverPriorSupply
import A211384Track22FiniteJointLossLength

/-!
# Measuring the two multiplier chains by the prime factors of their indices
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem prior_depth_drop (h : CornerPrior z i j u v) (hi : CornerIndex z i)
    (hj : CornerIndex z j) : jointLength u + jointLength v < jointLength i + jointLength j := by
  obtain ⟨hu,hv,h₁,h₂,hl⟩ := h
  rcases (Nat.le_of_dvd hi.1 h₁).eq_or_lt with rfl|he
  · exact Nat.add_lt_add_left (joint_length_drops hv.1 (by omega) h₂) _
  rcases (Nat.le_of_dvd hj.1 h₂).eq_or_lt with rfl|hf
  · exact Nat.add_lt_add_right (joint_length_drops hu.1 he h₁) _
  exact Nat.add_lt_add (joint_length_drops hu.1 he h₁) (joint_length_drops hv.1 hf h₂)

theorem prior_joint_depth (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hc : ∀ i j, CornerIndex z i → CornerIndex z j → originJoint p q z d i j∣b)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (ht : i+j≤n) :
    cornerRaw p q z i j∣b^(jointLength i+jointLength j+1)*d := by
  induction n generalizing i j with
  | zero => have := hi.1;omega
  | succ n ih =>
    have hl : cornerBefore p q z i j∣b^(jointLength i+jointLength j)*d := by
      apply (corner_before_spec hz).mpr
      intro v w hv
      have hg := prior_depth_drop hv hi hj
      have h₁ := hv.2.2.2.2
      exact Nat.dvd_trans (ih hv.1 hv.2.1 (by omega)) (Nat.mul_dvd_mul_right
        (Nat.pow_dvd_pow _ hg) _)
    have hr : 0<cornerRaw p q z i j := Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos
      (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1))
      (positive (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hj.1)))

    have hh := hc _ _ hi hj
    unfold originJoint at hh
    rw [corner_identity hp hq hz hi hj] at hr hh ⊢
    rw [Nat.pow_succ']
    exact corner_strip_discount (Nat.pos_of_mul_pos_right hr) (Nat.pos_of_mul_pos_left hr) hl hh

theorem prior_joint_cap (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hc : ∀ i j, CornerIndex z i → CornerIndex z j → originJoint p q z d i j∣b) :
    requirement p q z∣b^(2*jointLength z-1)*d := by
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  have h₁ := joint_length_drops hi.1 hi.2.1 hi.2.2
  have h₂ := joint_length_drops hj.1 hj.2.1 hj.2.2
  change cornerRaw p q z i j∣_
  exact Nat.dvd_trans (prior_joint_depth hp hq hz hc hi hj (Nat.le_refl _))
    (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow _ (by omega)) _)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_depth_drop
#print axioms A211384Rounding.LastFall.prior_joint_depth
#print axioms A211384Rounding.LastFall.prior_joint_cap
