import A211384Track22FiniteSpanWindowFiveVirtual

/-!
# Two successive product bounds on a triple of odd-prime deletions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j : Nat}

theorem Prior.span_window_cube (h : Prior n)
    (hn : p*v≤n) (hi : 5≤ i) (hp : IsPrime p) (hh : 2<p)
    (hr : 7≤r) (ha : p+2≤r) (he : 2*v=r*i) :
    a (p*i)^3≤a (p*v-1)^2*a i := by
  let w := (p*i+2)/3
  let k := (p+1)/2
  have h₀ := Nat.mul_le_mul_right i hr
  have h₁ := Nat.mul_le_mul (by omega : 3≤p) hi
  have h₂ := Nat.mul_le_mul_left p h₀
  rw [←he,Nat.mul_left_comm,Nat.mul_left_comm p 2] at h₂
  have h₃ := Nat.mul_le_mul_right i (show 2*k<r by unfold k;omega)
  have h₄ := Nat.mul_le_mul_right i (show p≤3*k by unfold k;omega)
  rw [Nat.succ_mul,Nat.mul_assoc,←he] at h₃
  rw [Nat.mul_assoc] at h₄
  have h₅ : 1<w ∧ 9*w<p*v ∧ w≤k*i ∧ p*i≤3*w := by unfold w;omega
  have h₆ := h.product (by decide : 0<3) (by decide : 0<3) h₅.1 (.inl (by decide))
    (by omega)
  have h₇ := Nat.mul_lt_mul_of_pos_left (by omega : k*i<v) (by omega : 0<p)
  have h₈ := h.product (by omega : 0<p) (by unfold k;omega : 0<k)
    (by omega : 1< i) (.inl (odd_prime_not_even hp (by omega))) (by omega)
  have h₉ := Nat.le_trans (Nat.mul_le_mul (term_mono h₅.2.2.2) (term_mono h₅.2.2.2))
    (Nat.le_trans h₆ (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(3*w)≤p*v-1))))
  have ht := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₅.2.2.1))
    (Nat.le_trans h₈ (Nat.mul_le_mul_right _ (term_mono (by omega : p*(k*i)≤p*v-1))))
  rw [Nat.pow_succ,Nat.pow_two,Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h₉) (by
    rw [Nat.mul_assoc,Nat.mul_comm (a w),Nat.mul_assoc (a (p*v-1))]
    exact Nat.mul_le_mul_left _ ht)

theorem Prior.span_window_odd_triple (h : Prior n) (hn : p*v≤n) (hv : 0<v)
    (hp : IsPrime p) (hh : 2<p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (ha : p<r) (hb : r<s) (hc : s<t) (hi : 2*v=r*i) (hj : 2*v=s*j) (hk : 2*v=t*k)
    (ho : k<j) (ho' : j< i) :
    a (p*i)*a (p*j)*a (p*k)≤a (p*v-1)^2*a i := by
  have h₁ := lane_small_prime hr (by omega)
  have h₂ := lane_small_prime hs (by omega)
  have h₃ := lane_small_prime ht (by omega)
  have h₄ := span_window_five_aux (by omega) hi hj hs (by omega) hb (by omega)
  by_cases he : 7≤r
  · have := odd_prime_not_even hp (by omega)
    have := odd_prime_not_even hr (by omega)
    have h₅ := h.span_window_cube hn h₄ hp hh he (by omega) hi
    rw [Nat.pow_succ,Nat.pow_two] at h₅
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (term_mono
      (Nat.mul_le_mul_left p ho'.le))) (term_mono (Nat.mul_le_mul_left p (by omega)))) h₅
  obtain ⟨rfl,rfl⟩ : p=3 ∧ r=5 := by have := odd_prime_not_even hp (by omega);omega
  have h₅ := Nat.mul_le_mul_right k (by omega : 11≤t)
  have h₆ := h.product (by decide : 0<3) (by decide : 0<2) (by omega : 1< i)
    (.inl (by decide)) (by omega)
  rw [Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc (a (3*v-1))]
  exact Nat.mul_le_mul (term_mono (by omega)) (Nat.le_trans
    (Nat.mul_le_mul (term_mono (by omega : 3*j≤3*i)) (term_mono (by omega : 3*k≤2*i)))
    (Nat.le_trans h₆ (Nat.mul_le_mul_right _ (term_mono (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_window_cube
#print axioms A211384Rounding.Prior.span_window_odd_triple
