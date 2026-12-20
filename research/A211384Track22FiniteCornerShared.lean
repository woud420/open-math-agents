import A211384Track22FiniteCornerDouble

/-!
# Descent from either missing supplier with no bound on the top multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.corner_shared (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hb : 3≤b) (ht : 2*2^(10*b*(2*z.log2-1))≤a (z-1)) :
    CornerDouble p q z b :=
  corner_double h.pair.left h.pair.right (by omega) hb (h.corner_one hz hs hf hh ht)

theorem Peak.corner_shared_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hb : 3≤b) (ht : 2*2^(10*b*(2*z.log2-1))≤a (z-1))
    (he : ¬CornerDouble p q z b) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc (fun hf=>he (h.corner_shared hz hs hf hh hb ht))

theorem corner_uniform_shared (b : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q z, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → CornerDouble p q z b := by
  obtain ⟨w,hw⟩ := corner_parameter b b
  refine ⟨w+27,?_⟩
  intro p q z h hz hs hf hh
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  apply h.corner_shared (by omega) hs hf hh hb
  apply Nat.le_trans _ (hw _ _ h.before (by omega) hn)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rw [←Nat.mul_add,←Nat.mul_assoc 10 b]
  exact Nat.mul_le_mul_left _ (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.corner_shared
#print axioms A211384Rounding.Peak.corner_shared_descent
#print axioms A211384Rounding.corner_uniform_shared
