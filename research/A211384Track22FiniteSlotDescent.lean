import A211384Track22FiniteSlotPower

/-!
# Polynomial growth and the earlier composite from a failed proposal
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slot_power_descent (b k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → multiplier (p*q*z)≤b*z^k →
      ¬SlotSix z → 2*Q p (q*z)^2*modulus z≤multiplier (p*q*z)*Q p z^2*a (z-1) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := slot_polynomial b k
  refine ⟨w+26,?_⟩
  intro p q z h hz hc hs hm ho hu
  exact h.test_descent (by omega) hc fun hf =>
    Nat.not_le_of_lt (hw p q z h (by omega) hs hf hm ho).2 hu

theorem slot_power_cubic (b k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → ¬Nat.Prime z → 3≤p →
      (test p q z).oneSided (a (z-1)+2) → multiplier (p*q*z)≤b*z^k →
      ¬SlotSix z → 2*Q p (q*z)^3≤weight p z*multiplier (p*q*z)*Q p z^2 →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := slot_polynomial b k
  refine ⟨w+26,?_⟩
  intro p q z h hz hc hp hs hm ho hu
  apply h.test_descent (by omega) hc
  intro hf
  have ht := (hw p q z h (by omega) hs hf hm ho).1
  obtain ⟨hk,hh⟩ := h.large_bound (by omega) hp
  exact Nat.not_le_of_lt (h.origin_cubic (by omega) hs hf ht hk hh) hu

end A211384Rounding
#print axioms A211384Rounding.slot_power_descent
#print axioms A211384Rounding.slot_power_cubic
