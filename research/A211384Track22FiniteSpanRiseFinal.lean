import A211384Track22FiniteSpanRiseFull

/-!
# Descent with a logarithmic bound on support or an absent prime cluster
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_rise_final (b d : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → w≤z → ¬Nat.Prime z →
      (test 2 q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots 2 q z+1) →
      6*Q q (z-1)≤Q q z*a (z-1) →
      (∀ r∈z.primeFactors,r<q → spanRisePart q z r≤b*z^d) →
      ((∃ k,4*2^k≤q+1 ∧ z.primeFactors.card≤2*k+2) ∨
        (7≤q ∧ ∃ t, z≤2^(t^2) ∧ ¬SpanRiseEither z q t)) →
      FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  obtain ⟨w,hw⟩ := slot_root_power b d
  refine ⟨w+196,?_⟩
  intro q z h hz hn hs hh h₀ hl ht
  have hp := h.pair.right.large
  have hv := hw _ z h.before (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  rcases ht with ⟨k,hk,hc⟩|⟨hq,t,ht,he⟩
  · apply h.test_descent (by omega) hn
    intro hf
    have hd := (h.drop_high (by omega) hs hf hh).resolve_right (Nat.not_lt_of_ge h₀)
    obtain ⟨r,hr,hr',hr''⟩ := h.span_rise_full (by omega) hs hf hh hd hk hc (by omega)
    have := hl r hr hr'
    omega
  exact h.span_rise_either_descent (by omega) hs hh h₀ hq ht hn
    (fun r hr hr'=>by have := hl r hr hr';omega) he

theorem span_rise_log_descent (b d : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → w≤z → ¬Nat.Prime z →
      (test 2 q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots 2 q z+1) →
      6*Q q (z-1)≤Q q z*a (z-1) →
      (∀ r∈z.primeFactors,r<q → spanRisePart q z r≤b*z^d) →
      z.primeFactors.card+2≤2*Nat.log 2 (q+1) →
      FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  obtain ⟨w,hw⟩ := span_rise_final b d
  refine ⟨w,?_⟩
  intro q z h hz hn hs hh h₀ hl ht
  have hp : 3≤q := by have := h.pair.right.large;have := h.pair.odd;omega
  have hk : 2≤Nat.log 2 (q+1) := Nat.le_log_of_pow_le (by decide) (by omega)
  refine hw _ _ h hz hn hs hh h₀ hl (.inl ⟨Nat.log 2 (q+1)-2,?_,by omega⟩)
  rw [show (4:Nat)=2^2 by decide,←Nat.pow_add,Nat.add_sub_of_le hk]
  exact Nat.pow_log_le_self _ (by omega)

end A211384Rounding
#print axioms A211384Rounding.span_rise_final
#print axioms A211384Rounding.span_rise_log_descent
