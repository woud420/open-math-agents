import A211384Track22RecoverPriorDepth

/-!
# Bounding the contribution of all shared steps using multiplicity depth
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

variable {m : ℕ}

theorem prior_chain_share (hu : (2*priorCost p q z c m)^4 ≤ a (z-1))
    (hv : (b^(2*jointLength z-1))^4 ≤ a (z-1)) :
    (2*(b^(2*jointLength z-1)*priorCost p q z c m))^2 ≤ a (z-1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←Nat.pow_mul,show 2*2=4 by decide,Nat.mul_left_comm,Nat.mul_pow,Nat.pow_two (a _)]
  exact Nat.mul_le_mul hv hu

theorem prior_need_chain (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hc : 0<c) (hb : 0<b)
    (hu : (2*priorCost p q z c m)^4 ≤ a (z-1))
    (hv : (b^(2*jointLength z-1))^4 ≤ a (z-1)) :
    ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧ ¬originJoint p q z (priorTotal p q z c m) i j ∣ b := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have he := (h.high_slot (by omega) hs hf hh).2.1
  by_contra! ht
  obtain ⟨_,hl,hr⟩ := h.step_resets (by omega) (by omega) hs hf
  have hg := prior_joint_cap (b:=b) (d:=priorTotal p q z c m) hp hq (by omega) hl hr ht
  have hw := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb)
    (Nat.mul_pos (prior_cost_pos hp' hq' hc) (Nat.mul_pos (joint_far_pos hp') (joint_far_pos hq')))) hg
  change _ ≤ b^(2*jointLength z-1)*(priorCost p q z c m*(jointFar p z*jointFar q z)) at hw
  rw [←Nat.mul_assoc] at hw
  exact Nat.not_lt_of_ge (prior_chain_share hu hv) (origin_two_cost
    (h.before.joint_far hp hz hn he) (h.before.joint_far hq hz hn he)
    (lt_of_lt_of_le hh (Nat.mul_le_mul_left _ (le_trans (corner_slot_limit hp.large hq.large
      (by omega)) hw))))


theorem prior_chain_room (hz : 9 ≤ z) (hb : b ≤ z^k)
    (ht : 2 ^ (Nat.log 2 (z-1))^2 < a (z-1)^32)
    (he : 512*k*jointLength z ≤ z.log2) :
    (b^(2*jointLength z-1))^4 ≤ a (z-1) := by
  let L := Nat.log 2 (z-1)
  have hl : 3 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have hu : z ≤ 2^(L+1) := by
    have hi : z-1 < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) (z-1)
    omega
  have hv : z.log2 ≤ L+1 := by
    rw [Nat.log2_eq_log_two]
    exact le_trans (Nat.log_mono_right hu) (by rw [Nat.log_pow (by decide : 1 < 2)])
  have hg : 2*(k*((2*jointLength z-1)*(4*32))) ≤ L+1 := by
    apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k
      (Nat.mul_le_mul_right _ (Nat.sub_le (2*jointLength z) 1))))
    exact le_trans (by apply Nat.le_of_eq;ring : 2*(k*(2*jointLength z*(4*32))) ≤ 512*k*jointLength z) (he.trans hv)
  apply (Nat.pow_le_pow_iff_left (by decide : 32≠0)).mp
  apply le_trans _ ht.le
  rw [←Nat.pow_mul,←Nat.pow_mul]
  apply le_trans (Nat.pow_le_pow_left (hb.trans (Nat.pow_le_pow_left hu _)) _)
  rw [←Nat.pow_mul,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change (L+1)*(k*((2*jointLength z-1)*(4*32))) ≤ L^2
  nlinarith

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_chain_share
#print axioms A211384Rounding.LastFall.prior_need_chain
#print axioms A211384Rounding.LastFall.prior_chain_room
