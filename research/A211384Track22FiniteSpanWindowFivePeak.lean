import A211384Track22FiniteSpanWindowFiveHigh

/-!
# A five-prime window for binary high-slot peaks at even bases
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanEvenWindow (x : Nat) :=
  2310∣x ∨ 2730∣x ∨ 3570∣x ∨ 3990∣x ∨ SpanFiveWindow 20736 x

theorem SpanFirstFour.window (h : SpanFirstFour x) : SpanEvenWindow (2*x) := by
  obtain ⟨t,ht,hx,he⟩ := h
  have hh := ht.dvd
  unfold SpanEvenWindow
  rcases he with rfl|rfl|rfl|rfl <;> omega

theorem Peak.span_even_window (h : Peak 2 q x) (hx : 26≤x) (he : 2∣x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hf : (test 2 q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) :
    SpanEvenWindow x := by
  have hc := (h.high_slot hx hs hf hh).2.1
  have hn := Nat.le_mul_of_pos_left x (by have := h.pair.right.large;omega : 0<2*q)
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hu := (h.binary_odd_high hx hs hf hh).2
  obtain ⟨y,rfl⟩ := he
  by_cases hv : SpanFirstFour y
  · exact hv.window
  obtain ⟨hy,hy'⟩ := small_four_not_prime twoPrime (by omega) hc
  refine .inr (.inr (.inr (.inr ?_)))
  by_contra ht
  exact Nat.not_lt_of_ge (h.before.span_five_even_high hy hn hy' ha hb hv ht) hu

theorem Peak.span_even_window_earlier (h : Peak 2 q x) (hx : 26≤x) (he : 2∣x)
    (hc : ¬Nat.Prime x) (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) (ht : ¬SpanEvenWindow x) :
    FailedComposite 2 q x ∧ Earlier (2*q*x) :=
  h.test_descent hx hc fun hf=>ht (h.span_even_window hx he hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.SpanFirstFour.window
#print axioms A211384Rounding.Peak.span_even_window
#print axioms A211384Rounding.Peak.span_even_window_earlier
