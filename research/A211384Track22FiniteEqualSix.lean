import A211384Track22OriginEqual
import A211384Track22FiniteScalePeak
import A211384Track22FiniteSlotCharge

/-!
# An unconditional six-prime requirement for equal prime sides at high slots
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.both_root_drop (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hl : Q p z*a (z-1)<6*Q p (z-1))
    (hr : Q q z*a (z-1)<6*Q q (z-1)) :
    SlotSix z := by
  have ht := (h.crossing (by omega)).two_falls hl hr
  rw [(h.step_resets (by omega) (by omega) hs hf).1,←Nat.pow_two,←Nat.pow_succ] at ht
  rcases h.slot_charge (by omega) hs hf hh with h₁|h₁
  · exact h₁
  have hn := (h.high_slot (by omega) hs hf hh).1
  have hu := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h₁ ht)
  have hd : 18≤Nat.sqrt z := Nat.le_sqrt.mpr (by omega)
  have := term_mono hd
  rw [show a 18=120 by decide] at this
  omega

theorem Peak.equal_six (h : Peak p p z) (hz : 26≤z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) :
    SlotSix z ∧ 30030≤z ∧ (¬2∣z → 255255≤z) := by
  have hn := (h.high_slot hz hs hf hh).1
  have ht := h.equal_fall (by omega) hs hf hh
  have hv := h.both_root_drop (by omega) hs hf hh ht ht
  refine ⟨hv,?_⟩
  rcases hv with ⟨he,ho⟩|h₁
  · exact ⟨ho.even_minimum (by omega) he,fun h₂=>False.elim (h₂ he)⟩
  have := h₁.minimum (by omega)
  omega

theorem Peak.earlier_equal (h : Peak p p z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (ho : ¬SlotSix z ∨ z<30030 ∨ (¬2∣z ∧ z<255255))
    (hj : 2*(slots p p z+1)≤a (z-1) →
      2*Q p (p*z)^2*modulus z≤multiplier (p*p*z)*Q p z^2*a (z-1)) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent hz hc
  intro hf
  by_cases he : 2*(slots p p z+1)≤a (z-1)
  · have ht := h.origin_quadratic hz hs hf he
    rw [(h.step_resets (by omega) (by omega) hs hf).1] at ht
    exact Nat.not_lt_of_ge (hj he) ht
  obtain ⟨h₁,h₂,h₃⟩ := h.equal_six hz hs hf (by omega)
  rcases ho with ho|ho|⟨ho,hv⟩
  · exact ho h₁
  · omega
  exact Nat.not_lt_of_ge (h₃ ho) hv

end A211384Rounding
#print axioms A211384Rounding.Peak.both_root_drop
#print axioms A211384Rounding.Peak.equal_six
#print axioms A211384Rounding.Peak.earlier_equal
