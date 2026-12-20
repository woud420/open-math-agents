import A211384Track22OriginScalePeak
import A211384Track22FiniteNearPeak

/-!
# Descent whenever the square or the weighted bound fails
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.earlier_square_high (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hm : modulus z≤a (z-1)^2 ∨ Q p (q*z)*modulus z≤Q p z*a (z-1)^2 ∨
      (3≤p ∧ Q p (q*z)^2≤weight p z*Q p z*a (z-1))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases hm with hm|hm|⟨hp,hm⟩
  · exact Nat.not_lt_of_ge hm (h.modulus_square_high hz hs hf hh)
  · rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hm
    exact Nat.not_lt_of_ge hm (h.price_square_high hz hs hf hh)
  obtain ⟨hk,hi⟩ := h.large_bound (by omega) hp
  exact Nat.not_lt_of_ge hm (h.price_square_endpoint hz hs hf hh hk hi)

theorem Peak.earlier_square_binary (h : Peak 2 q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hm : modulus z≤(a (z-1)+1)^2 ∨ Q 2 (q*z)*modulus z≤Q 2 z*(a (z-1)+1)^2) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨ha,hb⟩ := h.binary_above_square hz hs hf hh
  rcases hm with hm|hm
  · exact Nat.not_lt_of_ge hm hb
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hm
  exact Nat.not_lt_of_ge hm ha

theorem Peak.earlier_price_jump (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hj : 2≤slots p q z)
    (hu : (a (z-1)+1+3*slots p q z)*Q p (q*z)*modulus z≤
      4*slots p q z*Q p z*a (z-1)*(a (z-1)+2)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hu
  exact Nat.not_lt_of_ge hu (h.price hz hs hf hj)

end A211384Rounding
#print axioms A211384Rounding.Peak.earlier_square_high
#print axioms A211384Rounding.Peak.earlier_square_binary
#print axioms A211384Rounding.Peak.earlier_price_jump
