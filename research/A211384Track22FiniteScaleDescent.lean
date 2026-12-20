import A211384Track22FiniteScaleCombined

/-!
# Descent for separated divisors and uniform consequences
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.scale_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hm : 16*multiplier (p*q*z)≤a (Nat.sqrt z) ∨ p=q)
    (he : ¬ScaleTriple z) : FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>he (h.scale_three hz hs hf hh hm)

theorem Peak.scale_two_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (he : (32*multiplier (2*q*z)≤a (Nat.sqrt z)^2 ∧ ¬ScaleNeed z 3) ∨
      (32*multiplier (2*q*z)^2≤a (Nat.sqrt z)^3 ∧
        (∃ d, d<z ∧ a z≤Q 2 z*a d) ∧ ¬ScaleNeed z 4)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases he with ⟨hm,he⟩|⟨hm,⟨d,hd,hu⟩,he⟩
  · exact he (h.scale_four hz hs hf hh hm)
  exact he (h.scale_five hz hs hf hh hd hu hm)

theorem scale_polynomial (b k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → multiplier (p*q*z)≤b*z^k →
      ScaleTriple z ∧ (p=2 → ScaleNeed z 3 ∧ (15∣z → 19≤q → ScaleNeed z 4)) := by
  obtain ⟨w,hw⟩ := slot_root_power b k
  refine ⟨w+27,?_⟩
  intro p q z h hz hs hf hh hm
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ha := hw _ z h.before (by omega)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  have ht := Nat.le_trans (Nat.mul_le_mul_left _ hm) ha
  refine ⟨h.scale_three (by omega) hs hf hh (.inl ht),?_⟩
  rintro rfl
  have hv := h.scale_combined (by omega) hs hf hh ht
  refine ⟨hv.2.1,?_⟩
  rintro ⟨t,rfl⟩ hq'
  exact hv.2.2 ⟨10*t,by omega,h.origin_fifteen_span hq'⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.scale_descent
#print axioms A211384Rounding.Peak.scale_two_descent
#print axioms A211384Rounding.scale_polynomial
