import A211384Track22FiniteSpanGroupEvenPair

/-!
# Three doubling intervals at an even base outside the smallest support
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_even_front_three (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : 1< i) (hj : 1<j)
    (hp : IsPrime p) (hr : IsPrime r)
    (hl : 2<p) (ha : p<r) (hb : r<s)
    (ep : x=p*i) (er : x=r*j) (es : x=s*k)
    (h₁ : k<j) (h₂ : j< i) (ho : 11≤s) :
    Q 2 i*Q 2 j*Q 2 k*a k≤a (2*x-1) := by
  have h₃ := Nat.mul_le_mul_right i (by omega : 3≤p)
  have h₄ := Nat.mul_le_mul_right j (by omega : 4≤r)
  have h₅ := lane_small_prime hr (by omega)
  by_cases he : r=5
  · subst r
    have := Nat.mul_le_mul_right k ho
    rw [Nat.mul_assoc (_ * _) (Q 2 k),quot]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 2*k≤j)))
      (h.span_even_double hn (by omega) h₂ hj)
  by_cases hf : 2*p≤s
  · have h₆ := span_room_le (by omega : 0<p) ep es (by omega : 2*p≤1*s)
    have h₇ := span_room_le (by omega : 0<r) er ep (by
      have := Nat.mul_le_mul_left (r-2) (by omega : 3≤p)
      rw [Nat.mul_comm _ 3] at this
      omega : 2*r≤(r-2)*p)
    have h₈ := Nat.mul_lt_mul_of_pos_right (by omega : r-2<r) (by omega : 0<j)
    have h₉ := odd_prime_not_even hr (by omega)
    rw [Nat.mul_comm (Q 2 i)]
    exact h.span_even_lanes hn hj hi (by decide : 0<1)
      (by omega : 0<r-2) (by decide) (by omega) (by omega) (by omega) (by omega)
  have h₆ := lane_small_prime hp (by omega)
  by_cases hg : 11≤p
  · exact h.span_even_lanes hn hi hj (by decide : 0<3) (by decide : 0<7)
      (by decide) (by decide) (by omega) (by omega)
      (by have := Nat.mul_le_mul_right i hg;omega)
  have : p=7 := by omega
  subst p
  have := Nat.mul_le_mul_right j (by omega : 11≤r)
  exact h.span_even_lanes hn hi hj (by decide : 0<3) (by decide : 0<5)
    (by decide) (by decide) (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_even_front_three
