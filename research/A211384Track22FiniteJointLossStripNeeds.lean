import A211384Track22FiniteJointLossStripRow

/-!
# Direct descent if the exceptional denominator and the payable base remainder both have small support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_strip_support_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (ht : (requirement 2 q z).primeFactors.card≤2)
    (hv : z.primeFactors.card≤8 ∨ ¬15∣z ∨
      ∃ d, 0<d ∧ d≤a (z/135) ∧ (residual (C 3 5 (z/15)) d).primeFactors.card≤6) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  have hy := lt_of_lt_of_le hh (Nat.mul_le_mul_left _
    (corner_slot_limit h.pair.left.large h.pair.right.large (by omega : 0<z)))
  have hd : requirement 2 q z∣Q 2 z := by
    rw [need_eq (by decide) (Nat.zero_lt_of_lt h.pair.right.large) (by omega)]
    exact residual_dvd ..
  rcases hv with hv|hv|⟨d,hm,hu,hv⟩
  · exact h.joint_peel_descent hz hc hs hh ho hd ht (by omega) hv
  · apply h.test_descent (by omega) hc
    intro hf
    obtain ⟨x,hx,_⟩ := h.joint_peel_binary hz hs hf hc hd ht (by omega)
    exact hv ⟨x,hx⟩
  exact h.joint_strip_descent hz hc hs hh ho hd ht (by omega) hv hm hu

theorem joint_ratio_raw_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hv : riseZ p q z∣d) (hd : 0<d)
    (he : Nat.gcd (requirement p q z) d^2*jointRatioFund p q z ≤
      (slots p q z*cornerNum p q z)^2) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hx := joint_ratio_fund_pos (z:=z) (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hq)
  have ht := Nat.mul_le_mul_left (Nat.gcd (requirement p q z) d^2)
    (Nat.le_of_dvd hx (h.joint_ratio_fund hz hs hf hv hd))
  rw [←Nat.mul_pow,Nat.mul_comm (Nat.gcd ..),residual_mul] at ht
  exact Nat.not_lt_of_ge (le_trans ht he) (Nat.pow_lt_pow_left
    (corner_num_slots hp hq (by omega : 0<z)).1 (by decide))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_strip_support_descent
#print axioms A211384Rounding.joint_ratio_raw_descent
