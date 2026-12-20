import A211384Track22FiniteGreedyOriginTriad

/-!
# A polynomial denominator or a shared prime power without size restrictions on either side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_tri_bound (hz : 0<z) : originTriFee b z≤z^(60*b) := by
  unfold originTriFee
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (tie_lcm_limit b) _) _)
  apply le_trans _ (Nat.pow_le_pow_left (Nat.log2_self_le hz.ne') _)
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [←Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.sub_le (2*z.log2) 1))
  exact Nat.le_of_eq (by ring)

theorem origin_tri_eventual (b : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q z, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) →
        OriginTriad p q z b ∨ (lossDiv p q z≤originTriFee b z ∧ OriginUnique p q z (z^(60*b))) := by
  obtain ⟨w,hw⟩ := slot_root_power 1 (60*b+60*b)
  refine ⟨w+27,?_⟩
  intro p q z h hz hs hf hh
  have hv := hw _ _ h.before (by omega : w≤z) (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)))
  have hr := le_trans hv (term_mono (show Nat.sqrt z≤z-1 by have := Nat.sqrt_lt_self h.base;omega))
  rw [Nat.one_mul,Nat.pow_add] at hr
  rcases lt_or_ge (originTriFee b z) (lossDiv p q z) with he|he
  · exact .inl (h.origin_triad (by omega) hs hf hh hb he)
  exact .inr ⟨he,h.origin_unique (le_trans he (origin_tri_bound (by omega))) (by omega)⟩

theorem origin_tri_descent (b : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) →
      ¬OriginTriad p q z b → ¬OriginUnique p q z (z^(60*b)) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := origin_tri_eventual b hb
  exact ⟨w+26,fun p q z h hz hc hs hh ht he=>h.test_descent (by omega) hc
    (fun hf=>he ((hw p q z h (by omega) hs hf hh).resolve_left ht).2)⟩

end A211384Rounding
#print axioms A211384Rounding.origin_tri_bound
#print axioms A211384Rounding.origin_tri_eventual
#print axioms A211384Rounding.origin_tri_descent
