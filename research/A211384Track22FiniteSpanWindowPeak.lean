import A211384Track22FiniteSpanWindowLeast

/-!
# Short prime windows and earlier failures for all high-slot peaks
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanAnyWindow (x : Nat) :=
  (2∣x ∧ (210∣x ∨ SpanWindow 216 x)) ∨
  (¬2∣x ∧ ∃ r, Factor x r ∧ 2<r ∧ SpanAbove x r ∧ SpanWindow ((2*r)^3) x)

theorem Prior.span_any_window_high (h : Prior n) (hx : 26≤x) (hn : x≤n)
    (hc : SmallFour x) (ha : a x=modulus x)
    (hh : a (x-1)^2<a x) :
    SpanAnyWindow x := by
  have ht : ¬a x*a 2≤a (x-1)^2 := by rw [show a 2=3 by decide];omega
  by_cases he : 2∣x
  · refine .inl ⟨he,?_⟩
    obtain ⟨v,rfl⟩ := he
    by_cases hd : 105∣v
    · exact .inl (Nat.mul_dvd_mul_left 2 hd)
    right
    obtain ⟨hv,hv'⟩ := small_four_not_prime twoPrime (by omega) hc
    by_contra hh'
    have h₁ := h.span_window_even hv hn hv' ha hd hh'
    apply ht
    rw [←quot 2 v,Nat.mul_right_comm,Nat.pow_two]
    exact Nat.mul_le_mul h₁ (term_mono (by omega))
  refine .inr ⟨he,?_⟩
  let P := fun p=>Factor x p
  have hm : ∃ p, P p := by
    obtain ⟨p,_,_,_,fp,_⟩ := hc
    exact ⟨p,fp⟩
  classical
  have hp : Factor x (Nat.find hm) := Nat.find_spec hm
  have hl : 2<Nat.find hm := by
    have := hp.prime.large
    by_contra! hw
    apply he
    rw [show 2=Nat.find hm by omega]
    exact hp.dvd
  have hh₁ : SpanAbove x (Nat.find hm) := fun _ hp _=>Nat.find_min' hm hp
  refine ⟨_,hp,hl,hh₁,?_⟩
  generalize Nat.find hm=r at hp hl hh₁ ⊢
  obtain ⟨fr,v,rfl⟩ := hp
  have hv := Nat.pos_of_mul_pos_left (by omega : 0<r*v)
  by_contra ht'
  exact ht (h.span_least_window fr hl hv hn hh₁ he hc ha ht')

theorem Peak.span_any_window (h : Peak p q x) (hx : 26≤x)
    (hs : (test p q x).oneSided (a (x-1)+2))
    (hf : (test p q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots p q x+1)) :
    SpanAnyWindow x := by
  have hc := h.high_slot hx hs hf hh
  have hx' := hc.1
  have hn := Nat.le_mul_of_pos_left x (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  exact h.before.span_any_window_high hx hn hc.2.1 ha (by rw [ha];exact h.modulus_square_high (by omega) hs hf hh)

theorem Peak.span_any_window_earlier (h : Peak p q x) (hx : 26≤x) (hc : ¬Nat.Prime x)
    (hs : (test p q x).oneSided (a (x-1)+2))
    (hh : a (x-1)<2*(slots p q x+1)) (ht : ¬SpanAnyWindow x) :
    FailedComposite p q x ∧ Earlier (p*q*x) :=
  h.test_descent hx hc fun hf=>ht (h.span_any_window hx hs hf hh)

theorem Peak.span_four_window (h : Peak 2 q x) (hx : 26≤x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hf : (test 2 q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) :
    SpanWindow 2744 x := by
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
    have hv := h.before.span_window_high hx hn hc hb he (fun hw=>ht (hw.weaken (by decide)))
    rw [show a 2=3 by decide,Nat.mul_comm _ 3] at hv
    omega
  have h₁ := (h.high_slot hx hs hf hh).1
  have h₂ := Nat.mul_le_mul_right v (by omega : p≤7)
  by_contra ht'
  exact Nat.not_lt_of_ge (h.before.span_odd_window hp ht (by omega) hn.le he ha hb
    (fun hw=>ht' (hw.weaken (by rcases ht with rfl|rfl|rfl <;> decide))))
    (h.binary_odd_high hx hs hf hh).2

theorem Peak.span_four_window_earlier (h : Peak 2 q x) (hx : 26≤x) (hc : ¬Nat.Prime x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) (ht : ¬SpanWindow 2744 x) :
    FailedComposite 2 q x ∧ Earlier (2*q*x) :=
  h.test_descent hx hc fun hf=>ht (h.span_four_window hx hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_any_window_high
#print axioms A211384Rounding.Peak.span_any_window
#print axioms A211384Rounding.Peak.span_any_window_earlier
#print axioms A211384Rounding.Peak.span_four_window
#print axioms A211384Rounding.Peak.span_four_window_earlier
