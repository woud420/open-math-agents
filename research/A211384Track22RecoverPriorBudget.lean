import A211384Track22RecoverPriorCosts

/-!
# Paying for the full grid and an arbitrary common divisor with spare height
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

variable {m : ℕ}

theorem prior_cost_bound (hz : 1<z) (hc : c ≤ z^(m*#z.primeFactors)) :
    priorCost p q z c m ≤ z^(5*m*#z.primeFactors) := by
  rw [show 5*m*#z.primeFactors = m*#z.primeFactors+m*#z.primeFactors+
    2*m*#z.primeFactors+m*#z.primeFactors by ring,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (prior_rows_bound (by omega)) (prior_rows_bound (by omega)))
    (prior_cells_bound (by omega))) hc

theorem prior_cost_room (m : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ p q c n, Prior n → z ≤ n → c ≤ z^(m*#z.primeFactors) →
      (2*priorCost p q z c m)^4 ≤ a (z-1) := by
  filter_upwards [prior_root ((1+5*m)*4),eventually_ge_atTop 2] with z hw hz
  intro p q c n h hn hc
  have hv := card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1<z))
  have ht : 2 ≤ z^(1*#z.primeFactors) :=
    le_trans hz (le_trans (by rw [Nat.pow_one] : z ≤ z^1)
      (Nat.pow_le_pow_right (by omega : 0<z) (by omega)))
  apply le_trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul ht (prior_cost_bound (p:=p) (q:=q) (by omega) hc)) _)
  rw [←Nat.pow_add,←Nat.pow_mul,show (1*#z.primeFactors+5*m*#z.primeFactors)*4 =
    (1+5*m)*4*#z.primeFactors by ring]
  exact le_trans (hw _ h hn).le (term_mono (by have := Nat.sqrt_lt_self (by omega : 1<z);omega))

theorem prior_cost_share (hu : (2*priorCost p q z c m)^4 ≤ a (z-1))
    (hv : (b^(2*z.log2-1))^4 ≤ a (z-1)) :
    (2*(b^(2*z.log2-1)*priorCost p q z c m))^2 ≤ a (z-1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←Nat.pow_mul,show 2*2=4 by decide,Nat.mul_left_comm,Nat.mul_pow,Nat.pow_two (a _)]
  exact Nat.mul_le_mul hv hu

theorem prior_need_origin (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hc : 0<c) (hb : 0<b)
    (hu : (2*priorCost p q z c m)^4 ≤ a (z-1))
    (hv : (b^(2*z.log2-1))^4 ≤ a (z-1)) :
    ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧ ¬originJoint p q z (priorTotal p q z c m) i j ∣ b := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have he := (h.high_slot (by omega) hs hf hh).2.1
  by_contra! ht
  obtain ⟨_,hl,hr⟩ := h.step_resets (by omega) (by omega) hs hf
  have hg := origin_joint_cap (b:=b) (d:=priorTotal p q z c m) hp hq (by omega) hl hr ht
  have hw := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb)
    (Nat.mul_pos (prior_cost_pos hp' hq' hc) (Nat.mul_pos (joint_far_pos hp') (joint_far_pos hq')))) hg
  change _ ≤ b^(2*z.log2-1)*(priorCost p q z c m*(jointFar p z*jointFar q z)) at hw
  rw [←Nat.mul_assoc] at hw
  exact Nat.not_lt_of_ge (prior_cost_share hu hv) (origin_two_cost
    (h.before.joint_far hp hz hn he) (h.before.joint_far hq hz hn he)
    (lt_of_lt_of_le hh (Nat.mul_le_mul_left _ (le_trans (corner_slot_limit hp.large hq.large
      (by omega)) hw))))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_cost_bound
#print axioms A211384Rounding.LastFall.prior_cost_room
#print axioms A211384Rounding.LastFall.prior_cost_share
#print axioms A211384Rounding.LastFall.prior_need_origin
