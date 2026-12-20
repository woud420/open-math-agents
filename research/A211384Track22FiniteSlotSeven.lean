import A211384Track22FiniteSixUpper

/-!
# Seven prime factors at equal sides or with a small top multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slot_seven (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hm : 2*multiplier (p*q*z)≤z) : SevenFactors z := by
  apply h.seven_cube hz hs hf hh _ (h.slot_six hz hs hf hh hm)
  exact Nat.lt_of_lt_of_le (h.slot_cube hz hs hf hh) (Nat.mul_le_mul_right _ (by omega))

theorem Peak.both_seven (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hl : Q p z*a (z-1)<6*Q p (z-1))
    (hr : Q q z*a (z-1)<6*Q q (z-1)) :
    SevenFactors z := by
  have hn := (h.high_slot hz hs hf hh).1
  have ht := (h.crossing (by omega)).two_falls hl hr
  rw [(h.step_resets (by omega) (by omega) hs hf).1,←Nat.pow_two,←Nat.pow_succ] at ht
  exact h.seven_cube hz hs hf hh (Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_right _ (by omega)))
    (h.both_root_drop (by omega) hs hf hh hl hr)

theorem Peak.equal_seven (h : Peak p p z) (hz : 26≤z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) : SevenFactors z := by
  have hn := (h.high_slot hz hs hf hh).1
  have ht := h.equal_fall (by omega) hs hf hh
  exact h.both_seven hz hs hf hh ht ht

theorem Peak.seven_descent (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (ho : ¬SevenFactors z) (hm : p=q ∨ 2*multiplier (p*q*z)≤z)
    (hj : 2*(slots p q z+1)≤a (z-1) →
      2*Q p (q*z)^2*modulus z≤multiplier (p*q*z)*Q p z^2*a (z-1)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent hz hc
  intro hf
  by_cases he : 2*(slots p q z+1)≤a (z-1)
  · have ht := h.origin_quadratic hz hs hf he
    rw [(h.step_resets (by omega) (by omega) hs hf).1] at ht
    exact Nat.not_lt_of_ge (hj he) ht
  rcases hm with rfl|hm
  · exact ho (h.equal_seven hz hs hf (by omega))
  exact ho (h.slot_seven hz hs hf (by omega) hm)

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_seven
#print axioms A211384Rounding.Peak.both_seven
#print axioms A211384Rounding.Peak.equal_seven
#print axioms A211384Rounding.Peak.seven_descent
