import A211384Track22RecoverPriorRevenue

/-!
# Earlier multiplier growth with unrestricted side primes and multiplicities
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem prior_full_power :
    ∀ᶠ z : ℕ in atTop, ∀ p q, Peak p q z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<16*requirement p q z → z < jointStepShare p q z^128 := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp prior_bit_length
  filter_upwards [eventually_ge_atTop (w+257)] with z hz
  intro p q h hs hf hh
  let L := Nat.log 2 (z-1)
  let K := jointStages p q z+4
  let V := jointStepShare p q z
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have hl : 8 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have hu : z ≤ 2^(L+1) := by
    have hi : z-1 < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) (z-1)
    omega
  have hv : z.log2 ≤ L+1 := by
    rw [Nat.log2_eq_log_two]
    exact le_trans (Nat.log_mono_right hu) (by rw [Nat.log_pow (by decide : 1 < 2)])
  have hk : K ≤ L+6 := by
    have he := joint_stages_le (p:=p) (q:=q) h.base
    have hf := joint_length_log (by omega : 0<z)
    unfold K
    omega
  have ht : 2^(L^2)<(V^K)^32 := lt_trans (hw (z-1) (by omega) _ h.before (by omega))
    (Nat.pow_lt_pow_left (h.joint_exact_scale (by omega) hs hf hh) (by decide))
  rw [←Nat.pow_mul] at ht
  have ha : (L+1)*(K*32) ≤ L^2*128 := by
    apply le_trans (Nat.mul_le_mul (by omega : L+1≤2*L)
      (Nat.mul_le_mul_right 32 (by omega : K ≤ 2*L)))
    apply Nat.le_of_eq
    ring
  apply (Nat.pow_lt_pow_iff_left (by unfold K;positivity : K*32≠0)).mp
  change z^(K*32)<(V^128)^(K*32)
  rw [←Nat.pow_mul V,Nat.mul_comm 128,Nat.pow_mul V]
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left ht (by decide : 128≠0))
  apply le_trans (Nat.pow_le_pow_left hu _)
  rw [←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) ha

theorem prior_part_limit (hz : 0 < z) (he : b ≤ z^k) (hl : k*d ≤ u) : b^d ≤ z^u := by
  apply le_trans (Nat.pow_le_pow_left he _)
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right hz hl

theorem prior_part_descent (m : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ p q, Peak p q z → p ≤ q → ¬z.Prime →
      (test p q z).oneSided (a (z-1)+2) →
      ((a (z-1)<2*(slots p q z+1) ∧ jointStepPart p q z ≤ z^m) ∨
        ((a (z-1)<2*(slots p q z+1) ∨
          (a z≤8*(a (z-1)-1) ∧ Q p z≠2*Q p (q*z))) ∧ jointStepShare p q z^128 ≤ z)) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  filter_upwards [prior_full_power,prior_part,prior_big_bits (m*200000000),
    eventually_ge_atTop 27] with z hx hy hl hz
  intro p q h hp hc hs hv
  apply h.test_descent (by omega) hc
  intro hf
  rcases hv with ⟨hh,he⟩|⟨hh,he⟩
  · apply (hy _ _ h hp hs hf hh).not_ge
    exact prior_part_limit (by omega) he hl
  exact (hx _ _ h hs hf (h.joint_overflow hz hs hf hh)).not_ge he

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_full_power
#print axioms A211384Rounding.LastFall.prior_part_limit
#print axioms A211384Rounding.LastFall.prior_part_descent
