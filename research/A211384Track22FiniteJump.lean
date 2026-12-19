import A211384Track22StepJump
import A211384Track22FiniteStrict

/-!
# Earlier composite descent from an upper bound on the base jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.step_count_failure (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hj : ¬StepJump z (slots p q z) (multiplier (p*q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  have hf : ¬(test p q z).fits (proposal a z 1 z) := by
    rw [show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega]
    exact fun he => hj (h.step_jump hz hs he)
  exact ⟨⟨z,1,hz,Nat.le_refl _,hc,one_dvd _,hf⟩,
    composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) hf⟩

theorem Peak.step_four_failure (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hj : 2≤slots p q z) (ht : a z≤4*(a (z-1)+2)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.step_count_failure hz hc hs
  rintro (⟨he,_⟩|⟨he,_⟩)
  · omega
  exact Nat.not_le_of_lt he (Nat.mul_le_mul (h.crossing (by omega)).slots_ge ht)

end A211384Rounding
#print axioms A211384Rounding.Peak.step_count_failure
#print axioms A211384Rounding.Peak.step_four_failure
