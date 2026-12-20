import A211384Track22FiniteSpanArchTail

/-!
# An explicit size obstruction and descent test for two odd divisor clusters
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B D i j : Nat} {e l : Finset Nat}

theorem Peak.span_arch_size (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (h₀ : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^4≤q)
    (hl : ∀ d∈e, SpanOddDiv z d ∧ SpanOddDiv z (t*d) ∧ t*d≤B^2 ∧ r≤d ∧ d≤s)
    (hr : r∈e) (hs' : s∈e) (hrs : r<s) (ht : 0<t) (hw : 5*s≤7*r)
    (ha : SpanOddDiv z p) (hb : s≤2*p)
    (hj : 3*p*(t*s+r)≤2*r*(t*s))
    (hd : 5^D≤B) (hd' : 0<D) (hc : 3≤e.card) :
    (B+1)^((e.card-2)*D+1)≤z := by
  have h₁ : SpanFall q z := ⟨h,hz,h₀⟩
  have h₂ := (h.high_slot (by omega) hs hf hh).2.1
  have h₃ := (h.step_resets (by omega) (by omega) hs hf).2.1
  have h₄ := h₁.arch_tail hq h₂ h₃ hl hr hs' hrs ht hw ha hb hj hd hd' hc
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) h₄) (span_tail_pow (by omega) _)

theorem Peak.span_arch_earlier (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (h₀ : 6*Q q (z-1)≤Q q z*a (z-1)) (hq : 24*B^4≤q)
    (hl : ∀ d∈e, SpanOddDiv z d ∧ SpanOddDiv z (t*d) ∧ t*d≤B^2 ∧ r≤d ∧ d≤s)
    (hr : r∈e) (hs' : s∈e) (hrs : r<s) (ht : 0<t) (hw : 5*s≤7*r)
    (ha : SpanOddDiv z p) (hb : s≤2*p)
    (hj : 3*p*(t*s+r)≤2*r*(t*s))
    (hd : 5^D≤B) (hd' : 0<D) (hc : 3≤e.card)
    (h₁ : z<(B+1)^((e.card-2)*D+1)) (hn : ¬Nat.Prime z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  exact Nat.not_lt_of_ge (h.span_arch_size hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge h₀))
    hq hl hr hs' hrs ht hw ha hb hj hd hd' hc) h₁

end A211384Rounding
#print axioms A211384Rounding.Peak.span_arch_size
#print axioms A211384Rounding.Peak.span_arch_earlier
