import A211384Track22SpanDivisor
import A211384Track22FinitePick

/-!
# A smaller jump after a passing test at a prime times a square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def SquareSurvival (t r : Nat) :=
  SquareLow t r ∧ (t=2 ∨
    24≤r ∧ r+1<t*(r*r) ∧ 2*a r<a (r+1) ∧ a (r+1)=modulus (r+1) ∧
      (ThreeDistinct (r+1) ∨ TwoSpans (r+1)))

theorem Prior.square_survival (h : Prior n) (hr : IsPrime r) (ht : IsPrime t)
    (hz : 26≤t*(r*r)) (hn : t*(r*r)<n)
    (hh : 2*a (t*(r*r)-1)<a (t*(r*r))) : SquareSurvival t r := by
  have hr' := hr.large
  have ht' := ht.large
  have hm := reset_large (by omega : 3≤t*(r*r)) hh
  have hi : t≠r := by
    rintro rfl
    have hv := Nat.mul_le_mul_left t ht'
    have hw := Nat.mul_le_mul_right (t*t) ht'
    have hc : cover t t (t*t) := by simpa only [Nat.pow_two] using ht.power_cover t 2
    rw [←pitch ht.large (by omega),modulus_repeated ht (by omega) hc,Nat.one_mul] at hm
    have := gap (by omega : t*t≤t*(t*t))
    omega
  have he := ((reset_face ht hr (by omega) hi (no_three_square hr ht) hm).tie h ht hr hi hr' hn).2.2.1
  by_cases ho : t=2
  · have hl : 5≤r := by
      by_contra! hu
      subst t
      have : r=3 := by have := odd_prime_not_even hr (by omega);omega
      subst r
      omega
    exact ⟨h.square_low hr ht hl hn he hh,.inl ho⟩
  have hv := h.odd_square_step hr ht ho hn hh
  exact ⟨h.square_low hr ht (by have := hv.1;omega) hn he hh,.inr hv⟩

theorem Peak.square_span (h : Peak p q (t*(r*r))) (hr : IsPrime r) (ht : IsPrime t)
    (hz : 26≤t*(r*r)) (hs : (test p q (t*(r*r))).oneSided (a (t*(r*r)-1)+2))
    (hn : ¬SquareSurvival t r) :
    FailedComposite p q (t*(r*r)) ∧ Earlier (p*q*(t*(r*r))) := by
  have hr' := hr.large
  have ht' := ht.large
  have h₁ := lt_index hr' (by omega : 0<r)
  have h₂ := lt_index ht' (by omega : 0<r*r)
  have hu := Nat.mul_le_mul h.pair.left.large h.pair.right.large
  apply wide_failure h hz
  · intro he
    rcases (prime_iff.mpr he).factors (r*r) (Nat.dvd_mul_left ..) with hv|hv <;> omega
  intro hf
  exact hn (h.before.square_survival hr ht hz (lt_index (by omega) (by omega))
    (h.step_strict (by omega) (by omega) hs hf))

end A211384Rounding
#print axioms A211384Rounding.Prior.square_survival
#print axioms A211384Rounding.Peak.square_span
