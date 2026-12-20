import A211384Track22FiniteSpanGroupOddHigh

/-!
# Four nearby odd prime factors at every binary high-slot peak
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem SpanFourDense.weaken {b c : Nat} (h : SpanFourDense b x) (hc : b≤c) :
    SpanFourDense c x := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hp,hr,hs,ht,h₁,h₂,h₃⟩ := h
  exact ⟨p,r,s,t,fp,fr,fs,ft,hp,hr,hs,ht,
    Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_right _ hc),
    Nat.lt_of_lt_of_le h₂ (Nat.mul_le_mul_right _ hc),
    Nat.lt_of_lt_of_le h₃ (Nat.mul_le_mul_right _ hc)⟩

theorem span_above_or_small (x : Nat) :
    SpanAbove x 11 ∨ ∃ p, Factor x p ∧ (p=3 ∨ p=5 ∨ p=7) ∧ SpanAbove x p := by
  classical
  by_cases he : SpanAbove x 11
  · exact .inl he
  right
  let P := fun p=>Factor x p ∧ 2<p
  have hm : ∃ p, P p := by
    unfold SpanAbove at he
    push Not at he
    obtain ⟨p,hp,hp',_⟩ := he
    exact ⟨p,hp,hp'⟩
  have ht : SpanAbove x (Nat.find hm) := fun p hp hh=>Nat.find_min' hm ⟨hp,hh⟩
  have hs : Nat.find hm < 11 := Nat.lt_of_not_ge fun hh=>he fun p hp hh'=>
    Nat.le_trans hh (ht p hp hh')
  obtain ⟨hp,hp'⟩ := Nat.find_spec hm
  refine ⟨_,hp,?_,ht⟩
  by_cases hh : Nat.find hm =3
  · exact .inl hh
  have := lane_small_prime hp.prime (by omega)
  omega

theorem Peak.span_four_dense (h : Peak 2 q x) (hx : 26≤x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hf : (test 2 q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) :
    SpanFourDense 343 x := by
  have hc : ¬IsPrime x := by
    intro hp
    have := h.step_strict (by omega) (by omega) hs hf
    rw [prime_step hp (by omega)] at this
    have := positive (by omega : 0<x-1)
    omega
  have hn : x<2*q*x := by
    have := Nat.mul_le_mul_right x (by have := h.pair.right.large;omega : 2≤2*q)
    omega
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  rcases span_above_or_small x with he|⟨p,⟨hp,v,rfl⟩,ht,he⟩
  · have hu := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
    by_contra ht
    have hv := h.before.span_group_high hx hn hc hb he (fun hw=>ht (hw.weaken (by decide)))
    rw [show a 2=3 by decide,Nat.mul_comm _ 3] at hv
    omega
  have h₁ := (h.high_slot hx hs hf hh).1
  have h₂ := Nat.mul_le_mul_right v (by omega : p≤7)
  by_contra ht'
  exact Nat.not_lt_of_ge (h.before.span_odd_high hp ht (by omega) hn.le he ha hb
    (fun hw=>ht' (hw.weaken (by rcases ht with rfl|rfl|rfl <;> decide))))
    (h.binary_odd_high hx hs hf hh).2

theorem Peak.span_four_earlier (h : Peak 2 q x) (hx : 26≤x) (hc : ¬Nat.Prime x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) (ht : ¬SpanFourDense 343 x) :
    FailedComposite 2 q x ∧ Earlier (2*q*x) :=
  h.test_descent hx hc fun hf=>ht (h.span_four_dense hx hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.SpanFourDense.weaken
#print axioms A211384Rounding.span_above_or_small
#print axioms A211384Rounding.Peak.span_four_dense
#print axioms A211384Rounding.Peak.span_four_earlier
