import A211384Track22FiniteSpanRiseEither

/-!
# Two explicit descent tests for a binary pair
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Peak.span_rise_cluster_descent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (h₀ : 6*Q q (z-1)≤Q q z*a (z-1)) (hq : 7≤q)
    (ht : z≤2^(t^2)) (hn : ¬Nat.Prime z)
    (hl : ∀ r∈z.primeFactors,q≤r) (he : ¬SpanRiseCluster z q t) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  have hd := (h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge h₀)
  exact he (h.span_rise_cluster hz hs hf hh hd hq hl ht)

theorem Peak.span_rise_either_descent (h : Peak 2 q z) (hz : 196≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (h₀ : 6*Q q (z-1)≤Q q z*a (z-1)) (hq : 7≤q)
    (ht : z≤2^(t^2)) (hn : ¬Nat.Prime z)
    (hl : ∀ r∈z.primeFactors,r<q → 13*spanRisePart q z r≤a (Nat.sqrt z))
    (he : ¬SpanRiseEither z q t) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  have hd := (h.drop_high (by omega) hs hf hh).resolve_right (Nat.not_lt_of_ge h₀)
  obtain ⟨r,hr,hq',hh'⟩ :=
    (h.span_rise_either (by omega) hs hf hh hd hq ht hz).resolve_left he
  exact Nat.not_le_of_gt hh' (hl _ hr hq')

end A211384Rounding
#print axioms A211384Rounding.Peak.span_rise_cluster_descent
#print axioms A211384Rounding.Peak.span_rise_either_descent
