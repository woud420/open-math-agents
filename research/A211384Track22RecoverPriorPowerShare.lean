import A211384Track22RecoverPriorBudget

/-!
# A polynomial lower bound for any common multiple of the residual shared factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem prior_share_core (hz : 9 ≤ z) (hk : 512 ≤ k) (hb : b^k ≤ z)
    (ht : 2 ^ (Nat.log 2 (z-1))^2 < a (z-1)^32) :
    (b^(2*z.log2-1))^4 ≤ a (z-1) := by
  let L := Nat.log 2 (z-1)
  have hl : 3 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have hu : z ≤ 2^(L+1) := by
    have hi : z-1 < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) (z-1)
    omega
  have hv : z.log2 ≤ L+1 := by
    rw [Nat.log2_eq_log_two]
    exact le_trans (Nat.log_mono_right hu) (by rw [Nat.log_pow (by decide : 1 < 2)])
  have he : (L+1)*((2*z.log2-1)*4*32) ≤ L^2*512 := by
    apply le_trans (Nat.mul_le_mul_left _ (show (2*z.log2-1)*4*32 ≤ (2*L+1)*4*32 by omega))
    nlinarith
  apply (Nat.pow_le_pow_iff_left (by decide : 32≠0)).mp
  apply le_trans _ ht.le
  apply (Nat.pow_le_pow_iff_left (by omega : k≠0)).mp
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
    show (2*z.log2-1)*(4*(32*k)) = k*((2*z.log2-1)*4*32) by ring,Nat.pow_mul b]
  apply le_trans (Nat.pow_le_pow_left (hb.trans hu) _)
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (he.trans (Nat.mul_le_mul_left _ hk))

theorem prior_share (m : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ p q c b, Peak p q z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c ≤ z^(m*#z.primeFactors) →
      0<b → b^512 ≤ z →
      ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧
        ¬originJoint p q z (priorTotal p q z c m) i j ∣ b := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp prior_bit_length
  filter_upwards [prior_cost_room m,eventually_ge_atTop (w+27)] with z ht hz
  intro p q c b h hs hf hh hc hc' hb hb'
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  exact prior_need_origin h (by omega) hs hf hh hc hb (ht p q c _ h.before hn hc')
    (prior_share_core (by omega) (by decide) hb' (hw _ (by omega) _ h.before (by omega)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_share_core
#print axioms A211384Rounding.LastFall.prior_share
