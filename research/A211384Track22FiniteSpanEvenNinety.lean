import A211384Track22FiniteSpanEvenForty

/-!
# A bounded largest prime outside the four smallest tuples
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_even_odd_mid (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : x=3*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (hr : IsPrime r) (ha : 5≤r) (hb : r<s) (hd : s<t)
    (hj' : 100≤j) (hk' : 100≤k) (hm' : 100≤m) (hv' : 100≤v)
    (hs : 37≤s) (ht : 38≤t) (hu : 93≤u) (hs' : s≤60) :
    SpanEvenUpper x i j k m v := by
  have h₀ := Nat.mul_le_mul_right j ha
  have h₁ := Nat.mul_le_mul_right m ht
  have h₂ := Nat.mul_le_mul_right v hu
  have h₃ := h.four_pair hn hj hk hr ha (by omega) hb (by omega) (by omega)
  have h₄ := h.span_cover (by decide : 0<5) (by decide : 0<3) (by decide)
    (by omega : 5<4*m) (by omega : 0<4*v)
    (span_room_le (by omega : 0<s) hk hm (by omega : 4*s≤5*t))
    (span_room_le (by omega : 0<s) hk hv (by omega : 4*s≤3*u))
    (by omega : 3*(4*m)+5*3≤ i+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h₄
  have h₅ := Nat.mul_le_mul (term_mono (by omega : x≤2*x-1))
    (term_mono (by omega : 4*i≤2*x-1))
  unfold SpanEvenUpper
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul h₅ (Nat.mul_le_mul h₃ h₄)) (Nat.le_of_eq (by ac_rfl)))


theorem Prior.span_even_ninety (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤p) (ha : p<r) (hb : r<s) (hd : s<t) (he : t<u)
    (hi' : 100≤ i) (hj' : 100≤j) (hk' : 100≤k) (hm' : 100≤m) (hv' : 100≤v)
    (ht' : s=7 → 23≤t) (hu : 93≤u) (hp' : p≤7) : SpanEvenUpper x i j k m v := by
  have h₀ := lane_small_prime hr (by omega)
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := odd_prime_not_even hp hl
  have h₃ := lane_small_prime ht (by omega)
  by_cases h₄ : 60≤s ∨ 4*s≤u
  · exact h.span_even_tail hn hi hj hk hm hv hp hr hs hl ha hb hd he hi' hj' hk' hm' hv' ht' h₄
  by_cases h₅ : p=3
  · subst p
    by_cases h₆ : 37≤s
    · exact h.span_even_odd_mid hn hi hj hk hm hv hr (by omega) hb hd hj' hk' hm' hv'
        h₆ (by omega) hu (by omega)
    exact h.span_even_odd_tail hn hi hj hk hm hv hr (by omega) hb hd hj' hk' hm' hv'
      (by omega) (by omega) hu (by omega)
  by_cases h₆ : 47≤s
  · exact h.span_even_at_least_five hn hi hj hk hm hv hp hr (by omega) ha hb h₆ hd he
      hi' hj' hk' hm' hv'
  exact h.span_even_forty hn hi hj hk hm hv hr (by omega) ha hb hd hi' hj' hm' hv'
    (by omega) (by omega) hu

end A211384Rounding
#print axioms A211384Rounding.Prior.span_even_odd_mid
#print axioms A211384Rounding.Prior.span_even_ninety
