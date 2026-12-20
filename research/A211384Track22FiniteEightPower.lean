import A211384Track22FiniteEightPeak

/-!
# Uniform exclusion of polynomial multipliers away from the seven-prime cluster
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem eight_polynomial (b k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      multiplier (p*q*z)≤b*z^k → ¬EightFactors z → ¬SevenCluster z →
      2*(slots p q z+1)≤a (z-1) ∧
      multiplier (p*q*z)*Q p z^2*a (z-1)<2*Q p (q*z)^2*modulus z := by
  obtain ⟨w,hw⟩ := slot_root_power b k
  refine ⟨w+26,?_⟩
  intro p q z h hz hs hf hm ho hl
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ht := hw _ z h.before (by omega)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  have hh : 2*(slots p q z+1)≤a (z-1) := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (h.eight_root_charge (by omega) hs hf he ho hl)
      (h.slot_cube (by omega) hs hf he))
    omega
  refine ⟨hh,?_⟩
  rw [←(h.step_resets (by omega) (by omega) hs hf).1]
  exact h.origin_quadratic (by omega) hs hf hh

theorem eight_power_descent (b k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → multiplier (p*q*z)≤b*z^k →
      ¬EightFactors z → ¬SevenCluster z → 2*Q p (q*z)^2*modulus z≤multiplier (p*q*z)*Q p z^2*a (z-1) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := eight_polynomial b k
  refine ⟨w+26,?_⟩
  intro p q z h hz hc hs hm ho hl hu
  exact h.test_descent (by omega) hc fun hf =>
    Nat.not_le_of_lt (hw p q z h (by omega) hs hf hm ho hl).2 hu

theorem eight_power_cubic (b k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → ¬Nat.Prime z → 3≤p →
      (test p q z).oneSided (a (z-1)+2) → multiplier (p*q*z)≤b*z^k →
      ¬EightFactors z → ¬SevenCluster z → 2*Q p (q*z)^3≤weight p z*multiplier (p*q*z)*Q p z^2 →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := eight_polynomial b k
  refine ⟨w+26,?_⟩
  intro p q z h hz hc hp hs hm ho hl hu
  apply h.test_descent (by omega) hc
  intro hf
  have ht := (hw p q z h (by omega) hs hf hm ho hl).1
  obtain ⟨hk,hh⟩ := h.large_bound (by omega) hp
  exact Nat.not_le_of_lt (h.origin_cubic (by omega) hs hf ht hk hh) hu

end A211384Rounding
#print axioms A211384Rounding.eight_polynomial
#print axioms A211384Rounding.eight_power_descent
#print axioms A211384Rounding.eight_power_cubic
