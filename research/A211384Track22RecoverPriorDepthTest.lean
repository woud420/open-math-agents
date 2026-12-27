import A211384Track22RecoverPriorChain

/-!
# An exceptional power at a small prime or a large common multiple of earlier sources
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

variable {m : ℕ}

theorem prior_multiplicity (hz : 0<z)
    (he : ¬512*k*jointLength z ≤ z.log2) :
    ∃ r ∈ z.primeFactors, r < 2^(1024*k) ∧ z.log2 < 1024*k*2^(1024*k)*z.factorization r := by
  let v := 1024*k
  have hk : 0 < k := by by_contra! h;rw [show k=0 by omega] at he;simp at he
  by_contra! hn
  let S := z.primeFactors.filter (fun r => r < 2^v)
  have hs : #S ≤ 2^v := by
    simpa only [card_range] using card_le_card
      (show S ⊆ range (2^v) from fun _ hr => mem_range.mpr (mem_filter.mp hr).2)
  have hl : v*(∑ r ∈ S, z.factorization r) ≤ z.log2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos v)
    rw [←Nat.mul_assoc,Nat.mul_comm (2^v) v,Finset.mul_sum]
    apply le_trans (sum_le_sum (g:=fun _ => z.log2)
      (fun r hr => hn r (mem_filter.mp hr).1 (mem_filter.mp hr).2))
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hs
  let T := z.primeFactors.filter (fun r => ¬ r < 2^v)
  have hu : v*(∑ r ∈ T,z.factorization r) ≤ z.log2 := by
    apply (Nat.le_log2 hz.ne').mpr
    rw [mul_sum,←prod_pow_eq_pow_sum]
    apply le_trans (prod_le_prod' (g:=fun r => r^z.factorization r) (fun r hr => by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (le_of_not_gt (mem_filter.mp hr).2) _))
    exact Nat.le_of_dvd hz (Nat.dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
      (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hz.ne').symm))
  have hd : v*jointLength z ≤ z.log2+z.log2 := by
    rw [joint_length_sum,←sum_filter_add_sum_filter_not _ (fun r=> r < 2^v),Nat.mul_add]
    exact Nat.add_le_add hl hu
  rw [show v = 2*(512*k) by unfold v;ring,Nat.mul_assoc] at hd
  omega

theorem prior_depth_test (m : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ p q c b k, Peak p q z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c ≤ z^(m*#z.primeFactors) →
      0<b → b ≤ z^k →
      (∃ i j, CornerIndex z i ∧ CornerIndex z j ∧
        ¬originJoint p q z (priorTotal p q z c m) i j ∣ b) ∨
      ∃ r ∈ z.primeFactors, r < 2^(1024*k) ∧ z.log2 < 1024*k*2^(1024*k)*z.factorization r := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp prior_bit_length
  filter_upwards [prior_cost_room m,eventually_ge_atTop (w+27)] with z ht hz
  intro p q c b k h hs hf hh hc hc' hb hb'
  by_cases he : 512*k*jointLength z ≤ z.log2
  · have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
      (Nat.zero_lt_of_lt h.pair.right.large))
    exact .inl (prior_need_chain h (by omega) hs hf hh hc hb (ht p q c _ h.before hn hc')
      (prior_chain_room (by omega) hb' (hw _ (by omega) _ h.before (by omega)) he))
  exact .inr (prior_multiplicity (by omega) he)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_multiplicity
#print axioms A211384Rounding.LastFall.prior_depth_test
