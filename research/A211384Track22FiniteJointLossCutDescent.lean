import A211384Track22FiniteJointLossCutBill

/-!
# Descent from disjoint sets of exceptional prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_cut_descent (h : Peak p q z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hv : riseZ p q z∣d) (hd : 0<d)
    (he : ∀ e⊆z.primeFactors, Nat.gcd (requirement p q z) d*jointCutBill p q z d e^4 ≤
      slots p q z*cornerNum p q z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨e,h₁,h₂⟩ := h.joint_cut_bill_large hz hs hf hv hd
  exact Nat.not_lt_of_ge (le_trans h₂ (he e h₁))
    (corner_num_slots h.pair.left.large h.pair.right.large (Nat.zero_lt_of_lt h.base)).1

theorem Peak.joint_cut_descent_wide (h : Peak p q z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hv : riseZ p q z∣d) (hd : 0<d)
    (he : ∀ e⊆z.primeFactors,b*(Nat.gcd (requirement p q z) d*jointCutBill p q z d e^4)
      ≤a (z-1))
    (hh : (2≤b ∧ a (z-1)<2*(slots p q z+1)) ∨
      (16≤b ∧ a z≤8*(a (z-1)-1) ∧ Q p z≠2*Q p (q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨e,h₁,h₂⟩ := h.joint_cut_bill_large hz hs hf hv hd
  apply Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left b h₂) (he e h₁))
  rcases hh with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact lt_of_lt_of_le h₄ (Nat.mul_le_mul h₃ (corner_slot_limit h.pair.left.large
      h.pair.right.large (Nat.zero_lt_of_lt h.base)))
  exact lt_of_lt_of_le (h.joint_overflow hz hs hf (Or.inr h₄)) (Nat.mul_le_mul_right _ h₃)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_cut_descent
#print axioms A211384Rounding.Peak.joint_cut_descent_wide
