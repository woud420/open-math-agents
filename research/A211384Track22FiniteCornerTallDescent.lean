import A211384Track22FiniteCornerTall

/-!
# Uniform descent when a simultaneous source condition fails
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_fee_bound (b : Nat) :
    ∃ w, ∀ n z, Prior n → w≤z → z≤n → cornerFee b z^4≤a (z-1) := by
  obtain ⟨w,hw⟩ := slot_root_power 1 (10*b*2*4)
  refine ⟨w+27,?_⟩
  intro n z h hz hn
  have hv := hw _ _ h (by omega) hn
  have hl := Nat.sqrt_lt_self (by omega : 1<z)
  rw [cornerFee,Nat.mul_pow,←Nat.pow_mul]
  have he : 10*b*(2*z.log2-1)*4≤z.log2*(10*b*2*4) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le (2*z.log2) 1)))
      (Nat.le_of_eq (by ring))
  have hh := Nat.pow_le_pow_right (by decide : 0<2) he
  rw [Nat.pow_mul 2 z.log2] at hh
  have hh := Nat.le_trans hh (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : z≠0)) _)
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh)
    (Nat.le_trans (by omega) (term_mono (by omega : Nat.sqrt z≤z-1)))

theorem Peak.corner_reach_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : cornerFee b z^4≤a (z-1)) (hr : z≤r*z.totient)
    (hv : ¬CornerReach p q z b r k d) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc (fun hf=>hv (h.corner_reach hz hs hf hh ht hr k d))

theorem corner_reach_uniform (b : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → ∀ k d, CornerReach p q z b (tieRho z) k d := by
  obtain ⟨w,hw⟩ := corner_fee_bound b
  refine ⟨w+27,?_⟩
  intro p q z h hz hs hf hh
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  exact h.corner_reach (by omega) hs hf hh (hw _ _ h.before (by omega) hn)
    (tie_totient_ratio (by omega))

end A211384Rounding
#print axioms A211384Rounding.corner_fee_bound
#print axioms A211384Rounding.Peak.corner_reach_descent
#print axioms A211384Rounding.corner_reach_uniform
