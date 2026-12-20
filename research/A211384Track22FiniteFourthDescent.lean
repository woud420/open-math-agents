import A211384Track22FiniteFourthAlign

/-!
# Testing both orientations for an earlier composite
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.fourth_aligned (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : z.primeFactors.card≤8) : FourthAligned p q z ∨ FourthAligned q p z := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  rcases hs with hs|hs
  · exact .inl (h.fourth_align_left hz hs hf hh ht)
  refine .inr (h.symm.fourth_align_left hz ?_
    ((h.symm.crossing (by omega)).reset h₂ h₁ (by omega)) (by rwa [slots_swap]) ht)
  simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
  rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)), Nat.mul_comm (Q q (z-1))]
  exact hs

theorem Peak.fourth_exclude (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : z.primeFactors.card≤8) (hl : ¬FourthAligned p q z) (hr : ¬FourthAligned q p z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  exact (h.fourth_aligned hz hs hf hh ht).elim hl hr

end A211384Rounding
#print axioms A211384Rounding.Peak.fourth_aligned
#print axioms A211384Rounding.Peak.fourth_exclude
