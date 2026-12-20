import A211384Track22FiniteSpanEvenUpper

/-!
# A large prime in a doubled deletion product
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_even_threes (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : x=3*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (hr : IsPrime r)
    (ha : 5≤r) (hb : r<s) (hc : 11≤s) (hd : s<t) (he : t<u)
    (hj' : 100≤j) (hk' : 100≤k) (hm' : 100≤m) (hv' : 100≤v) (ht : 60≤t) :
    SpanEvenUpper x i j k m v := by
  have h₀ := Nat.mul_le_mul_right j ha
  have h₁ := Nat.mul_le_mul_right m ht
  have h₂ := span_room_le (by omega : 0<s) hk hm (by omega : 1*s≤1*t)
  have h₃ := h.four_pair hn hj hk hr ha hc hb (by omega) (by omega)
  have h₄ := h.span_even_partial hn hm hv (by omega) he hm' (by omega)
    (e:=20) (.inr (.inr rfl))
  have h₅ := Nat.le_trans h₄ (Nat.mul_le_mul (term_mono (by omega : 20*m≤ i))
    (term_mono (by omega : m≤k)))
  have h₆ := Nat.mul_le_mul (term_mono (by omega : x≤2*x-1))
    (term_mono (by omega : 4*i≤2*x-1))
  unfold SpanEvenUpper
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul h₆ (Nat.mul_le_mul h₃ h₅)) (Nat.le_of_eq (by ac_rfl)))

theorem Prior.span_even_tail (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hl : 3≤p) (ha : p<r) (hb : r<s) (hd : s<t) (he : t<u)
    (hi' : 100≤ i) (hj' : 100≤j) (hk' : 100≤k) (hm' : 100≤m) (hv' : 100≤v)
    (ht : s=7 → 23≤t) (hu : 60≤s ∨ 4*s≤u) : SpanEvenUpper x i j k m v := by
  have h₀ := lane_small_prime hr (by omega)
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := odd_prime_not_even hp hl
  have h₃ := Nat.mul_le_mul_right i hl
  rcases hu with hu|hu
  · by_cases h₄ : p=3
    · subst p
      exact h.span_even_threes hn hi hj hk hm hv hr (by omega) hb (by omega) hd he hj'
        hk' hm' hv' (by omega)
    exact h.span_even_at_least_five hn hi hj hk hm hv hp hr (by omega) ha hb (by omega)
      hd he hi' hj' hk' hm' hv'
  have h₄ := span_room_le (by omega : 0<s) hk hv (by omega : 4*s≤1*u)
  have h₅ : a x*(a (4*i)*a (4*j)*a (4*k)*a (4*m)) ≤ a (2*x-1)^3*(a i*a j) := by
    by_cases h₆ : p=3
    · subst p
      exact h.four_three hn hi hj hk hm hr hs (by omega) hb hd ht
        (by omega) (by omega) (by omega)
    have h₇ := h.four_limit hn hi hj hk hm hp hr (by omega) ha hb hd (by omega)
      (by omega) (by omega) (by omega) (by omega)
    unfold FourLimit at h₇
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : x≤2*x-1)) h₇)
      (Nat.le_of_eq (by ac_rfl))
  unfold SpanEvenUpper
  rw [←Nat.mul_assoc,←Nat.mul_assoc _ _ (a k)]
  exact Nat.mul_le_mul h₅ (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_even_threes
#print axioms A211384Rounding.Prior.span_even_tail
