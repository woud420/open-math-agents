import A211384Track22FiniteCornerLinked

/-!
# Bounding the size of a shared prime power by uniform growth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.corner_two (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : 2*2^(10*(b*z.log2+d))≤a (z-1)) :
    CornerPriorPower p q z d ∨ CornerLinked p q z b := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  apply (h.corner_large hz hs hf hh (Nat.lcmUpto_pos d) (Nat.lcmUpto_pos b) _).imp
    (corner_lcm_loss (by omega)) (corner_lcm_pair hp hq (by omega))
  apply Nat.le_trans _ ht
  rw [Nat.mul_add,Nat.pow_add,←Nat.mul_assoc 10 b,Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (tie_lcm_limit b) _) (tie_lcm_limit d))

theorem Peak.corner_power_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : 2*2^(10*(b*z.log2+d))≤a (z-1))
    (hv : ¬CornerPriorPower p q z d) (he : ¬CornerLinked p q z b) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc (fun hf=>he ((h.corner_two hz hs hf hh ht).resolve_left hv))

theorem corner_parameter (b c : Nat) :
    ∃ w, ∀ n z, Prior n → w≤z → z≤n →
      2*2^(10*(b*z.log2+c*z.log2))≤a (z-1) := by
  obtain ⟨w,hw⟩ := slot_root_power 1 (10*(b+c))
  refine ⟨w+27,?_⟩
  intro n z h hz hn
  have hv := hw _ _ h (by omega) hn
  have hl := Nat.sqrt_lt_self (by omega : 1<z)
  rw [←Nat.add_mul,←Nat.mul_assoc,Nat.mul_comm (10*_),
    Nat.pow_mul]
  have := Nat.pow_le_pow_left (Nat.log2_self_le (by omega : z≠0)) (10*(b+c))
  exact Nat.le_trans (Nat.mul_le_mul_left _ this)
    (Nat.le_trans (by omega) (term_mono (by omega : Nat.sqrt z≤z-1)))

end A211384Rounding
#print axioms A211384Rounding.Peak.corner_two
#print axioms A211384Rounding.Peak.corner_power_descent
#print axioms A211384Rounding.corner_parameter
