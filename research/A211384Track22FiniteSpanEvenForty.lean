import A211384Track22FiniteSpanEvenTail

/-!
# Saving denominators by pairing the largest prime first
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_even_forty (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (hr : IsPrime r)
    (hl : 5≤p) (ha : p<r) (hb : r<s) (hd : s<t)
    (hi' : 100≤ i) (hj' : 100≤j) (hm' : 100≤m) (hv' : 100≤v)
    (hs : 4*p≤s) (hs' : s≤46) (hu : 93≤u) :
    SpanEvenUpper x i j k m v := by
  have h₀ := Nat.mul_le_mul_right i hl
  have h₁ := Nat.mul_le_mul_right v hu
  have h₂ := h.span_cover (by decide : 0<37) (by decide : 0<2) (by decide)
    (by omega : 37<4*i) (by omega : 0<4*v)
    (span_room_le (by omega : 0<s) hk hi (by omega : 4*s≤37*p))
    (span_room_le (by omega : 0<s) hk hv (by omega : 4*s≤2*u))
    (by omega) (by omega) hn
  have h₃ := h.four_pair hn hj hm hr (by omega) (by omega) (by omega) (by omega) (by omega)
  have h₄ := span_room_le (by omega : 0<p) hi hk (by omega : 4*p≤1*s)
  have h₅ := Nat.mul_le_mul (term_mono (by omega : x≤2*x-1)) (term_mono (by omega : 4*k≤ i))
  unfold SpanEvenUpper
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul h₅ (Nat.mul_le_mul h₂ h₃)) (Nat.le_of_eq (by ac_rfl)))

theorem Prior.span_even_odd_tail (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : x=3*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (hr : IsPrime r) (ha : 5≤r) (hb : r<s) (hd : s<t)
    (hj' : 100≤j) (hk' : 100≤k) (hm' : 100≤m) (hv' : 100≤v)
    (hs : 23≤s) (ht : 29≤t) (hu : 93≤u) (hs' : s≤39) :
    SpanEvenUpper x i j k m v := by
  have h₀ := Nat.mul_le_mul_right j ha
  have h₁ := Nat.mul_le_mul_right m ht
  have h₂ := Nat.mul_le_mul_right v hu
  have h₃ := h.four_pair hn hj hk hr ha (by omega) hb (by omega) (by omega)
  have h₄ := h.span_cover (by decide : 0<5) (by decide : 0<2) (by decide)
    (by omega : 5<4*m) (by omega : 0<4*v)
    (span_room_le (by omega : 0<s) hk hm (by omega : 4*s≤5*t))
    (span_room_le (by omega : 0<s) hk hv (by omega : 4*s≤2*u))
    (by omega : 2*(4*m)+5*2≤ i+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h₄
  have h₅ := Nat.mul_le_mul (term_mono (by omega : x≤2*x-1))
    (term_mono (by omega : 4*i≤2*x-1))
  unfold SpanEvenUpper
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul h₅ (Nat.mul_le_mul h₃ h₄)) (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_even_forty
#print axioms A211384Rounding.Prior.span_even_odd_tail
