import A211384Track22FiniteCofaceGreedy

/-!
# Descent from the full product of earlier increments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.face_joint (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    a (z-1)*faceCredits p q z z<2*faceDebits p q z z+faceCredits p q z z := by
  obtain ⟨he,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have ht := (face_balance_slots h.pair.left h.pair.right h.base he ha hb).1
  have hw := Nat.mul_le_mul_right (faceCredits p q z z)
    (show a (z-1)≤2*slots p q z+1 by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hw
  omega

theorem Peak.face_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (he : 2*faceDebits p q z z+faceCredits p q z z≤a (z-1)*faceCredits p q z z) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>Nat.not_le_of_gt (h.face_joint hz hs hf hh) he

theorem Peak.face_greedy_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (he : faceDebits p q z z≤multiplier (p*q*z)*faceCredits p q z z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨hh,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  exact Nat.not_le_of_gt ((face_equiv h.pair.left h.pair.right h.base hh ha hb).mp h.symm.loss) he

end A211384Rounding
#print axioms A211384Rounding.Peak.face_joint
#print axioms A211384Rounding.Peak.face_descent
#print axioms A211384Rounding.Peak.face_greedy_descent
