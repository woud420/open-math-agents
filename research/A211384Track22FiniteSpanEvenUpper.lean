import A211384Track22FiniteSpanEvenTriple

/-!
# Large third prime at a base coprime to three
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanEvenUpper (x i j k m v : Nat) :=
    a x*(a (4*i)*a (4*j)*a (4*k)*a (4*m)*a (4*v)) ≤
    a (2*x-1)^3*(a i*a j*a k)

theorem SpanEvenUpper.close {i j : Nat}
    (ha : SpanEvenUpper x i j k m v)
    (hi : 0< i) (hj : 0<j) (hk : 0<k) (hm : 100≤m) (hv : 0<v)
    (hb : a (2*(2*x))*(a i*a j*a k*a m*a v) ≤
      a x*(a (4*i)*a (4*j)*a (4*k)*a (4*m)*a (4*v))) :
    8*a (2*(2*x))≤a (2*x-1)^3 := by
  have hc := Nat.le_trans (by have := above (by omega : 1<m);omega : 8≤a m)
    (Nat.le_mul_of_pos_right _ (positive hv))
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (Nat.mul_pos (positive hi) (positive hj)) (positive hk))
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hb ha))

theorem Prior.span_even_at_least_five (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (hp : IsPrime p) (hr : IsPrime r)
    (hl : 5≤p) (ha : p<r) (hb : r<s) (hc : 47≤s) (hd : s<t) (he : t<u)
    (hi' : 100≤ i) (hj' : 100≤j) (hk' : 100≤k) (hm' : 100≤m) (hv' : 100≤v) :
    SpanEvenUpper x i j k m v := by
  unfold SpanEvenUpper
  have h₀ := Nat.mul_pos (by omega : 0<p) (by omega : 0< i)
  have h₁ := term_mono (by omega : x≤2*x-1)
  rw [Nat.pow_succ,Nat.pow_two]
  by_cases hr' : 11≤r
  · have h₂ := h.four_pair hn hi hj hp hl hr' ha (by omega) (by omega)
    have h₃ := h.span_even_sixty hn hj hk hm hv (by omega) (by omega) hb hd he hk'
      (by omega) hv'
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)) (Nat.le_of_eq (by ac_rfl)))
  have h₂ := h.four_pair hn hi hk hp hl (by omega) (by omega) (by omega) (by omega)
  have h₃ : r=7 := by have := lane_small_prime hr (by omega);omega
  subst r
  have h₄ := h.span_even_near_seven hn hj hm hv (by omega) he hj' hm' (by omega)
  have h₅ := span_room_le (by omega : 0<s) hk hm (by omega : 1*s≤1*t)
  have h₆ := Nat.le_trans h₄ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (term_mono (by omega : m≤k))))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₆)) (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.SpanEvenUpper.close
#print axioms A211384Rounding.Prior.span_even_at_least_five
