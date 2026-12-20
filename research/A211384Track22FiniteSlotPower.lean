import A211384Track22FiniteSlotCharge
import A211384Track22InterpPackDivisors

/-!
# Uniform exclusion of polynomial top multipliers on up to five primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slot_root_power (b k : Nat) :
    ∃ w, ∀ n z, Prior n → w≤z → z≤n → 16*(b*z^k)≤a (Nat.sqrt z) := by
  obtain ⟨w,hw⟩ := prior_power_uniform (16*b) k
  refine ⟨w+3,?_⟩
  intro n z h hz hn
  have hs := ps_sqrt (by omega : 3≤z)
  have h₁ := Nat.lt_succ_sqrt z
  have h₂ : z≤(2*Nat.sqrt z)^3 := by
    refine Nat.le_trans (Nat.le_of_lt h₁) ?_
    rw [←Nat.pow_two,Nat.pow_succ _ 2]
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega : Nat.sqrt z+1≤2*Nat.sqrt z) 2)
      (Nat.le_mul_of_pos_right _ (by omega))
  rw [←Nat.mul_assoc]
  exact hw n z _ h (by omega) h₂ (by omega)

theorem slot_polynomial (b k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      multiplier (p*q*z)≤b*z^k → ¬SlotSix z →
      2*(slots p q z+1)≤a (z-1) ∧
      multiplier (p*q*z)*Q p z^2*a (z-1)<2*Q p (q*z)^2*modulus z := by
  obtain ⟨w,hw⟩ := slot_root_power b k
  refine ⟨w+26,?_⟩
  intro p q z h hz hs hf hm ho
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ht := hw _ z h.before (by omega)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  have hh : 2*(slots p q z+1)≤a (z-1) := by
    apply Nat.le_of_not_lt
    intro he
    have := h.slot_root_cut (by omega) hs hf he ho
    omega
  refine ⟨hh,?_⟩
  rw [←(h.step_resets (by omega) (by omega) hs hf).1]
  exact h.origin_quadratic (by omega) hs hf hh

end A211384Rounding
#print axioms A211384Rounding.slot_root_power
#print axioms A211384Rounding.slot_polynomial
