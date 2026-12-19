import A211384Track22StepLoss
import A211384Track22FiniteSkipPeak

/-!
# Earlier composite witnesses from a single one-sided bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.step_witness (h : Peak p q z) (hi : 26 ≤ i) (hl : i ≤ z)
    (hc : ¬Nat.Prime i) (hd : d ∣ a i) (hs : (test p q z).oneSided (proposal a i d z))
    (ht : 5*a z≤9*a (z-1)) :
    ¬(test p q z).fits (proposal a i d z) ∧ Earlier (p*q*z) := by
  have hf := h.step_failure (by omega) proposal_pos hs ht
  exact ⟨hf,composite_from_failure h hi hl hc hd hf⟩

theorem Peak.step_witness_semi (h : Peak p q (r*t)) (hr : Nat.Prime r) (ht : Nat.Prime t)
    (hz : 26≤r*t) (hs : (test p q (r*t)).oneSided (a (r*t-1)+2)) :
    (∀ d, 0<d → ¬(test p q (r*t)).fits (proposal a (r*t) d (r*t))) ∧ Earlier (p*q*(r*t)) := by
  have hf := (h.step_base (by omega) (prime_iff.mpr hr) (prime_iff.mpr ht) hs).1
  have hc : ¬Nat.Prime (r*t) := by
    intro hp
    have := ((prime_iff.mpr hp).factors r (Nat.dvd_mul_right ..))
    have := lt_index ht.one_lt hr.pos
    rw [Nat.mul_comm t r] at this
    have := hr.one_lt
    omega
  exact ⟨hf,composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) (hf 1 (by decide))⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.step_witness
#print axioms A211384Rounding.Peak.step_witness_semi
