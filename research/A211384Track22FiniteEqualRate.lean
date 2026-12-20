import A211384Track22FiniteEqualNine
import A211384Track22FiniteSquareDilationRate

/-!
# A superpolynomial allowance for the greedy multiplier with at most eight prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.nine_descent (h : Peak p p z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hm : 108*multiplier (p*p*z)≤a (Nat.sqrt z)) (hl : z.primeFactors.card≤8) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have := h.nine_equal hz hs hf hh hm
  omega

theorem Peak.nine_two_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hl : Q p z*a (z-1)<b*Q p (z-1)) (hr : Q q z*a (z-1)<c*Q q (z-1))
    (hm : 3*multiplier (p*q*z)*(b*c)≤a (Nat.sqrt z)) (ht : z.primeFactors.card≤8) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have := h.nine_both hz hs hf hh hl hr hm
  omega

theorem nine_polynomial (b d : Nat) :
    ∃ w, ∀ p z, Peak p p z → w≤z → ¬Nat.Prime z →
      (test p p z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p p z+1) →
      multiplier (p*p*z)≤b*z^d → z.primeFactors.card≤8 →
      FailedComposite p p z ∧ Earlier (p*p*z) := by
  obtain ⟨w,hw⟩ := slot_root_power (7*b) d
  refine ⟨w+27,?_⟩
  intro p z h hz hc hs hh hm ht
  have hp := h.pair.left.large
  have hv := hw _ z h.before (by omega)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  rw [Nat.mul_assoc 7] at hv
  exact h.nine_descent (by omega) hc hs hh (by omega) ht

theorem Prior.root_dilation (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hl : k=Nat.log 2 (Nat.sqrt z)) (hh : b=Nat.log 2 k+1) (hu : 12≤b)
    (hv : c^(352*b)≤2^(k^2)) : c≤a (Nat.sqrt z) := by
  have he := h.dilation_log (Nat.lt_of_lt_of_le (Nat.sqrt_lt_self hz) hn) hl hh hu
  exact Nat.le_of_not_lt fun ht=>Nat.not_lt_of_ge (le_trans hv he) (Nat.pow_lt_pow_left ht (by omega))

theorem Peak.nine_rate (h : Peak p p z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hl : k=Nat.log 2 (Nat.sqrt z)) (hb : b=Nat.log 2 k+1) (hu : 12≤b)
    (hv : (108*multiplier (p*p*z))^(352*b)≤2^(k^2)) (ht : z.primeFactors.card≤8) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.nine_descent hz hc hs hh (h.before.root_dilation h.base
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
      (Nat.zero_lt_of_lt h.pair.left.large))) hl hb hu hv) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.nine_descent
#print axioms A211384Rounding.Peak.nine_two_descent
#print axioms A211384Rounding.nine_polynomial
#print axioms A211384Rounding.Prior.root_dilation
#print axioms A211384Rounding.Peak.nine_rate
