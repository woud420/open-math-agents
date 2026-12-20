import A211384Track22FiniteSpanWindowFiveThirdHigh

/-!
# Only the two smallest odd-prime supports can evade a five-prime window
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanFivePeak (x : Nat) :=
  2310∣x ∨ 2730∣x ∨
  SpanFiveWindow (if 2∣x then if 3∣x then 1296 else 20736 else 58^4) x

theorem Peak.span_five_peak (h : Peak 2 q x) (hx : 26≤x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hf : (test 2 q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) :
    SpanFivePeak x := by
  unfold SpanFivePeak
  by_cases ha : 2310∣x
  · exact .inl ha
  by_cases hb : 2730∣x
  · exact .inr (.inl hb)
  right
  right
  by_cases he : 2∣x
  · rw [if_pos he]
    by_cases ht : 3∣x
    · rw [if_pos ht]
      have hc := (h.high_slot hx hs hf hh).1
      have hn := Nat.le_mul_of_pos_left x (by have := h.pair.right.large;omega : 0<2*q)
      obtain ⟨ha',hb',_⟩ := h.step_resets (by omega) (by omega) hs hf
      have hu := (h.binary_odd_high hx hs hf hh).2
      obtain ⟨v,rfl⟩ := ht
      by_contra hn'
      exact Nat.not_lt_of_ge (h.before.span_five_third_high (by omega) ha hb (by omega)
        hn ha' hb' hn') hu
    rw [if_neg ht]
    rcases h.span_even_window hx he hs hf hh with h₁|h₁|h₁|h₁|h₁
    · exact False.elim (ha h₁)
    · exact False.elim (hb h₁)
    · omega
    · omega
    exact h₁
  rw [if_neg he]
  exact h.span_five_binary_window hx he hs hf hh

theorem Peak.span_five_earlier (h : Peak 2 q x) (hx : 26≤x) (hc : ¬Nat.Prime x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) (ht : ¬SpanFivePeak x) :
    FailedComposite 2 q x ∧ Earlier (2*q*x) :=
  h.test_descent hx hc fun hf=>ht (h.span_five_peak hx hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.Peak.span_five_peak
#print axioms A211384Rounding.Peak.span_five_earlier
