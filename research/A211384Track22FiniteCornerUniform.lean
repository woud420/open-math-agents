import A211384Track22FiniteCornerBudget

/-!
# The bounded power alternative and the equal prime case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_link_uniform (b c : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) →
      CornerPriorPower p q z (c*z.log2) ∨ CornerLinked p q z b := by
  obtain ⟨w,hw⟩ := corner_parameter b c
  refine ⟨w+27,?_⟩
  intro p q z h hz hs hf hh
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  exact h.corner_two (by omega) hs hf hh (hw _ _ h.before (by omega) hn)

theorem corner_equal_bound (hp : IsPrime p) (hz : 1<z) (hc : ¬Nat.Prime z)
    (ha : a (p*z)=modulus (p*z)) (hb : CornerBound p p z b) :
    requirement p p z∣b := by
  apply need_square hp hz (fun h=>hc (prime_iff.mp h)) ha
  intro r i hr _ he
  have hi := Nat.pos_of_mul_pos_left (by omega : 0<r*i)
  exact hb i ⟨hi,by rw [he];exact lt_index hr.large hi,⟨r,by rw [Nat.mul_comm i];exact he⟩⟩

theorem Peak.corner_equal_power (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hc : ¬Nat.Prime z)
    (ht : 2*2^(10*d)≤a (z-1)) : CornerPriorPower p p z d := by
  have hp := h.pair.left.large
  apply corner_lcm_loss (by omega)
  intro hb
  have ha := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hl := Nat.le_of_dvd (Nat.lcmUpto_pos d) (corner_equal_bound h.pair.left
    (by omega) hc ha hb)
  have hg := corner_slot_limit hp hp (by omega : 0<z)
  have := tie_lcm_limit d
  omega

end A211384Rounding
#print axioms A211384Rounding.corner_link_uniform
#print axioms A211384Rounding.corner_equal_bound
#print axioms A211384Rounding.Peak.corner_equal_power
