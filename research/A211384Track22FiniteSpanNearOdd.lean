import A211384Track22FiniteSpanNearPrice

/-!
# A square of the least prime fits below the earlier predecessor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_near_odd {b : Nat} (h : Prior n) (hb : SpanSmall x b)
    (hn : 210*x≤n) (hd : p*(r*(s*(t*y)))<105*x)
    (hp : IsPrime p) (hr : 1<r) (hs : 1<s) (ht : 1<t)
    (hi : 11≤p) (hj : p<r) (hk : r<s) (hl : s<t) (hy : 0<y)
    (hc : SpanSupport p r s t y) (hv : x≤13*v) :
    48*modulus (p*(r*(s*(t*y))))*b≤a (105*x-3)*a (28*x)*a (140*v) := by
  have h₀ := Nat.mul_le_mul_right (r*(s*(t*y))) hi
  have h₁ := term_mono (by omega : r*(s*(t*y))≤140*v)
  have h₂ := Nat.mul_le_mul (by omega : 12≤r) (Nat.mul_le_mul (by omega : 13≤s) hy)
  have h₃ := Nat.mul_le_mul_right (p*(r*(s*y))) (by omega : 14≤t)
  rw [Nat.mul_left_comm t p,Nat.mul_left_comm t r,Nat.mul_left_comm t s] at h₃
  have h₄ := h.span_near_upper hb hn (by omega : p*(r*(s*y))≤8*x) (by omega)
  have h₅ := Nat.mul_le_mul (by omega : 13≤s) (Nat.mul_le_mul (by omega : 1≤t) hy)
  have h₆ := Nat.mul_le_mul_right (s*(t*y)) hj
  rw [Nat.succ_mul] at h₆
  have h₇ := Nat.mul_le_mul_left p h₆
  rw [Nat.mul_add] at h₇
  have h₈ := Nat.le_mul_of_pos_left (s*(t*y)) (by omega : 0<p)
  have h₉ := h.product (by omega : 0<p) (by omega : 0<p)
    (by omega : 1<s*(t*y)) (.inl (odd_prime_not_even hp (by omega))) (by omega)
  have h₁₀ : Q p (s*(t*y))*Q p (r*(t*y))≤a (105*x-3) := by
    have ht' := Nat.mul_pos (by omega : 0<t) hy
    have hr' := Nat.mul_pos (by omega : 0<r) ht'
    have hu := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (t*y) hk.le)
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<s*(t*y)))
    rw [Nat.mul_right_comm,quot]
    apply Nat.le_trans _ (Nat.le_trans h₉ (Nat.mul_le_mul_right _ (term_mono (by omega))))
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_mul_of_pos_right _ (positive hr'))
      (by rw [quot];exact term_mono hu))
  have ha : 0<r*(s*(t*y)) := Nat.mul_pos (by omega) (by omega)
  rw [←pitch hp.large ha]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (span_delete hp hr hs ht hy hc)))) (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.mul_le_mul (Nat.mul_le_mul h₁₀ h₄) h₁))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_near_odd
