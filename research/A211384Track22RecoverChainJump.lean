import A211384Track22RecoverChainCount

/-!
# A relative jump at every retained ancestor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem chain_large (hs : 8*z ≤ 9*s) (hz : 100 ≤ z)
    (hk : (2^k)^2 ≤ z) (hj : j ≤ k) :
    3 ≤ chainAt s j ∧ z ≤ 16*(chainAt s j-1)^2 := by
  have he := (chainAt_range (by omega : 0 < s) j).2
  have ht := (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) hj) 2).trans hk
  have hh : z ≤ 4*(chainAt s j)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < z by omega)
    have : z^2 ≤ (2*(chainAt s j*2^j))^2 :=
      Nat.pow_le_pow_left (by omega) _
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.mul_assoc] at this
    rw [←sq]
    exact this.trans (Nat.mul_le_mul_left _ ht)
  have hi : 3 ≤ chainAt s j := by
    by_contra! hx
    have := Nat.pow_le_pow_left (by omega : chainAt s j ≤ 2) 2
    omega
  have hu := Nat.pow_le_pow_left (by omega : chainAt s j ≤ 2*(chainAt s j-1)) 2
  rw [Nat.mul_pow] at hu
  exact ⟨hi,by omega⟩

theorem MarkPair.transfers (h : MarkPair n z s t) (hz : 100 ≤ z)
    (hu : s+3 ≤ z) (hm : s ∉ chainMiss z k) (hk : (2^k)^2 ≤ z) (hj : j ≤ k) :
    a (chainAt s j-1) < Q 3 s*(a (chainAt s j)-a (chainAt s j-1)) := by
  have hs := h.span.1
  have he := h.adjacent
  induction j with
  | zero =>
    rw [show chainAt s 0 = s by unfold chainAt;rw [pow_zero,Nat.div_one];omega]
    exact h.step
  | succ j ih =>
    by_cases h₀ : j = 0
    · rw [h₀,show chainAt s (0+1) = t by unfold chainAt;rw [pow_one];omega]
      exact h.half
    have hl := (chain_large hs hz hk hj).1
    have hx := chainAt_down s (by omega : 2 ≤ j+1)
    have hh : 4*chainAt s (j+1) ≤ z := by
      have h₂ : chainAt s 2 = (s-1)/4+1 := rfl
      omega
    have hf := chain_clear (by omega) hm hj hl hh
    have hv := chainAt_half s j
    exact jump_transfer (by omega) hv.1 hv.2 hf (ih (by omega))

theorem chain_not_prime (h : Prior n) (hi : 3 ≤ i) (hn : i < n)
    (hz : 16*(11786^19+1)^2 ≤ z) (hu : z ≤ 16*(i-1)^2)
    (hk : a (i-1) < u*(a i-a (i-1))) (hl : u ≤ 2*z^2) :
    ¬i.Prime := by
  intro hp
  rw [prime_step (prime_iff.mpr hp) hi,Nat.add_sub_cancel_left,Nat.mul_one] at hk
  have ht := lower_nineteen h (by omega : 0 < i-1) (by omega)
  have hh : 11786^19+1 ≤ i-1 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left (hz.trans hu) (by decide))
  have hx : 11786^19*512 ≤ (i-1)^15 := by
    have hb := Nat.pow_le_pow_left hh 15
    exact le_trans (by decide +kernel) hb
  have hg : 11786^19*(2*z^2) ≤ (i-1)^19 := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2))).trans ?_
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc 2,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hx).trans (by rw [←Nat.pow_add])
  exact (hk.trans_le hl).not_ge (Nat.le_of_mul_le_mul_left (hg.trans ht) (by decide +kernel))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.chain_large
#print axioms A211384Rounding.LastFall.MarkPair.transfers
#print axioms A211384Rounding.LastFall.chain_not_prime
